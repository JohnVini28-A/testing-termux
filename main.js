// Create Bedrock - rede cinética em Script API (@minecraft/server 2.0.0)
//
// Como funciona (resumo):
//  - Fontes (manivela, roda d'água, motor criativo) calculam a rede conectada a cada
//    ~10 ticks (BFS pelos eixos/engrenagens) e gravam o resultado em netOf.
//  - Máquinas (prensa, moinho, furadeira) leem netOf: se a rede está ok e "fresca",
//    elas trabalham.
//  - Rede com estresse acima da capacidade, ou engrenagens que se travam, fica parada.
//
// Os números (RPM, capacidade, impacto) são aproximações. Ajuste na tabela PARTS.

import { world, system, ItemStack } from "@minecraft/server";

// ---------------------------------------------------------------------------
// Configuração
// ---------------------------------------------------------------------------
const NET_FRESH_TICKS = 8; // não recalcula a rede se ela tem menos ticks que isso
const POWER_TIMEOUT_TICKS = 25; // sem recálculo por esse tempo = rede parada
const MAX_NODES = 512; // limite de blocos por rede
const CRANK_ACTIVE_TICKS = 40; // quanto tempo a manivela gira após um clique
const DRILL_INTERVAL_TICKS = 20; // intervalo entre blocos quebrados pela furadeira

const DIRS = [
  { n: "up", axis: "y", dx: 0, dy: 1, dz: 0 },
  { n: "down", axis: "y", dx: 0, dy: -1, dz: 0 },
  { n: "north", axis: "z", dx: 0, dy: 0, dz: -1 },
  { n: "south", axis: "z", dx: 0, dy: 0, dz: 1 },
  { n: "east", axis: "x", dx: 1, dy: 0, dz: 0 },
  { n: "west", axis: "x", dx: -1, dy: 0, dz: 0 },
];

// kind: shaft | cog | source | consumer
const PARTS = {
  "create:shaft": { kind: "shaft" },
  "create:cogwheel": { kind: "cog" },
  "create:hand_crank": { kind: "source", mode: "crank", rpm: 32, capacity: 8 },
  "create:water_wheel": { kind: "source", mode: "water", rpm: 16, capacity: 16 },
  "create:creative_motor": { kind: "source", mode: "always", rpm: 64, capacity: 1024 },
  "create:mechanical_press": { kind: "consumer", impact: 8, run: runPress },
  "create:millstone": { kind: "consumer", impact: 4, run: runMillstone },
  "create:mechanical_drill": { kind: "consumer", impact: 4, run: runDrill },
};

const PRESS_RECIPES = {
  "minecraft:iron_ingot": { out: "create:iron_sheet", count: 1 },
  "minecraft:copper_ingot": { out: "create:copper_sheet", count: 1 },
  "minecraft:gold_ingot": { out: "create:gold_sheet", count: 1 },
};

const MILL_RECIPES = {
  "minecraft:cobblestone": { out: "minecraft:gravel", count: 1 },
  "minecraft:bone": { out: "minecraft:bone_meal", count: 3 },
  "minecraft:blaze_rod": { out: "minecraft:blaze_powder", count: 3 },
  "minecraft:wheat": { out: "create:wheat_flour", count: 1 },
};

const DRILL_BLACKLIST = new Set([
  "minecraft:bedrock",
  "minecraft:barrier",
  "minecraft:command_block",
  "minecraft:chain_command_block",
  "minecraft:repeating_command_block",
  "minecraft:structure_block",
  "minecraft:jigsaw",
  "minecraft:end_portal_frame",
  "minecraft:end_portal",
  "minecraft:reinforced_deepslate",
]);

// ---------------------------------------------------------------------------
// Estado em memória (não persiste entre sessões; é recalculado sozinho)
// ---------------------------------------------------------------------------
const netOf = new Map(); // chave do bloco -> rede
const crankUntil = new Map(); // chave da manivela -> tick até quando gira
const lastAction = new Map(); // chave da máquina -> último tick de ação

// ---------------------------------------------------------------------------
// Utilitários
// ---------------------------------------------------------------------------
function keyOf(dim, x, y, z) {
  return dim.id + "|" + x + "," + y + "," + z;
}

function keyOfBlock(block) {
  return keyOf(block.dimension, block.x, block.y, block.z);
}

function safeBlock(dim, x, y, z) {
  try {
    return dim.getBlock({ x: x, y: y, z: z }) ?? undefined;
  } catch (e) {
    return undefined;
  }
}

function axisOf(block) {
  try {
    const face = block.permutation.getState("minecraft:block_face");
    if (face === "up" || face === "down") return "y";
    if (face === "north" || face === "south") return "z";
    if (face === "east" || face === "west") return "x";
  } catch (e) {
    // ignora
  }
  return "y";
}

function isTransmission(info) {
  return info.part.kind === "shaft" || info.part.kind === "cog";
}

function nodeInfo(block) {
  if (!block) return undefined;
  let id;
  try {
    id = block.typeId;
  } catch (e) {
    return undefined;
  }
  const part = PARTS[id];
  if (!part) return undefined;
  return { part: part, axis: isTransmission({ part: part }) ? axisOf(block) : null };
}

// O eixo/engrenagem só aceita rotação pelas pontas; máquinas e fontes aceitam por qualquer face.
function accepts(info, dirAxis) {
  if (isTransmission(info)) return info.axis === dirAxis;
  return true;
}

// 0 = sem ligação, 1 = mesmo sentido, -1 = sentido invertido (engrenagens engrenadas)
function linkType(a, b, dirAxis) {
  if (accepts(a, dirAxis) && accepts(b, dirAxis)) {
    // máquina/fonte só se liga a eixo ou engrenagem, nunca direto a outra máquina/fonte
    if (!isTransmission(a) && !isTransmission(b)) return 0;
    return 1;
  }
  if (
    a.part.kind === "cog" &&
    b.part.kind === "cog" &&
    a.axis === b.axis &&
    dirAxis !== a.axis
  ) {
    return -1;
  }
  return 0;
}

function countAdjacentWater(block) {
  let n = 0;
  for (const d of DIRS) {
    const nb = safeBlock(block.dimension, block.x + d.dx, block.y + d.dy, block.z + d.dz);
    if (nb && (nb.typeId === "minecraft:water" || nb.typeId === "minecraft:flowing_water")) n++;
  }
  return n;
}

function isSourceActive(block, part, key, now) {
  if (part.mode === "always") return true;
  if (part.mode === "crank") return (crankUntil.get(key) ?? 0) > now;
  if (part.mode === "water") return countAdjacentWater(block) > 0;
  return false;
}

// ---------------------------------------------------------------------------
// Rede cinética
// ---------------------------------------------------------------------------
function buildNetwork(start) {
  const dim = start.dimension;
  const now = system.currentTick;
  const startInfo = nodeInfo(start);
  if (!startInfo) return undefined;

  const nodes = new Map();
  const startKey = keyOfBlock(start);
  nodes.set(startKey, { x: start.x, y: start.y, z: start.z, info: startInfo, dir: 1, axis: null, isStart: true });
  const queue = [startKey];
  let jammed = false;
  let truncated = false;

  while (queue.length > 0) {
    const k = queue.shift();
    const cur = nodes.get(k);
    const kind = cur.info.part.kind;

    for (const d of DIRS) {
      // fontes (exceto a inicial) são pontas; máquinas só deixam a rotação passar reto
      if (kind === "source" && !cur.isStart) continue;
      if (kind === "consumer" && cur.axis !== d.axis) continue;

      const nx = cur.x + d.dx;
      const ny = cur.y + d.dy;
      const nz = cur.z + d.dz;
      const nb = safeBlock(dim, nx, ny, nz);
      if (!nb) continue;
      const ni = nodeInfo(nb);
      if (!ni) continue;

      const t = linkType(cur.info, ni, d.axis);
      if (t === 0) continue;

      const nk = keyOf(dim, nx, ny, nz);
      const ndir = cur.dir * t;
      const seen = nodes.get(nk);
      if (seen) {
        if (isTransmission(seen.info) && seen.dir !== ndir) jammed = true;
        continue;
      }
      if (nodes.size >= MAX_NODES) {
        truncated = true;
        continue;
      }
      nodes.set(nk, {
        x: nx,
        y: ny,
        z: nz,
        info: ni,
        dir: ndir,
        axis: ni.part.kind === "consumer" ? d.axis : null,
        isStart: false,
      });
      queue.push(nk);
    }
  }

  let capacity = 0;
  let load = 0;
  let rpm = 0;
  let active = 0;
  for (const [k, n] of nodes) {
    const part = n.info.part;
    if (part.kind === "source") {
      const b = safeBlock(dim, n.x, n.y, n.z);
      if (b && isSourceActive(b, part, k, now)) {
        active++;
        capacity += part.capacity;
        rpm = Math.max(rpm, part.rpm);
      }
    } else if (part.kind === "consumer") {
      load += part.impact;
    }
  }

  const net = {
    tick: now,
    rpm: rpm,
    capacity: capacity,
    load: load,
    jammed: jammed,
    truncated: truncated,
    active: active,
    ok: !jammed && active > 0 && load <= capacity,
  };
  for (const k of nodes.keys()) netOf.set(k, net);
  return net;
}

function currentNet(block) {
  const net = netOf.get(keyOfBlock(block));
  if (!net) return undefined;
  if (system.currentTick - net.tick > POWER_TIMEOUT_TICKS) return undefined;
  return net;
}

function isPowered(block) {
  const net = currentNet(block);
  return !!(net && net.ok);
}

// ---------------------------------------------------------------------------
// Máquinas
// ---------------------------------------------------------------------------
function playSoundAt(dim, sound, x, y, z, volume, pitch) {
  try {
    dim.runCommand("playsound " + sound + " @a " + x + " " + y + " " + z + " " + volume + " " + pitch);
  } catch (e) {
    // ignora
  }
}

// Processa 1 item da pilha encontrada perto de 'center'. Retorna a localização usada ou undefined.
function processOneItem(dim, center, recipes) {
  const entities = dim.getEntities({ type: "minecraft:item", location: center, maxDistance: 1.0 });
  for (const ent of entities) {
    let stack;
    try {
      stack = ent.getComponent("minecraft:item").itemStack;
    } catch (e) {
      continue;
    }
    if (!stack) continue;
    const r = recipes[stack.typeId];
    if (!r) continue;

    const loc = ent.location;
    ent.remove();
    if (stack.amount > 1) {
      const rest = stack.clone();
      rest.amount = stack.amount - 1;
      dim.spawnItem(rest, loc);
    }
    dim.spawnItem(new ItemStack(r.out, r.count), loc);
    return loc;
  }
  return undefined;
}

function runPress(block) {
  // o item fica 1-2 blocos abaixo da prensa (deixe um vão de 1 bloco e coloque um bloco/laje embaixo)
  const center = { x: block.x + 0.5, y: block.y - 0.5, z: block.z + 0.5 };
  const loc = processOneItem(block.dimension, center, PRESS_RECIPES);
  if (loc) playSoundAt(block.dimension, "random.anvil_land", loc.x, loc.y, loc.z, 0.4, 1.4);
}

function runMillstone(block) {
  // o item é jogado em cima do moinho
  const center = { x: block.x + 0.5, y: block.y + 1.1, z: block.z + 0.5 };
  const loc = processOneItem(block.dimension, center, MILL_RECIPES);
  if (loc) playSoundAt(block.dimension, "step.gravel", loc.x, loc.y, loc.z, 0.8, 0.8);
}

function runDrill(block) {
  const key = keyOfBlock(block);
  const now = system.currentTick;
  if (now - (lastAction.get(key) ?? -9999) < DRILL_INTERVAL_TICKS) return;

  let facing = "north";
  try {
    facing = block.permutation.getState("create:facing") ?? "north";
  } catch (e) {
    // mantém north
  }
  const d = DIRS.find(function (x) {
    return x.n === facing;
  });
  if (!d) return;

  const target = safeBlock(block.dimension, block.x + d.dx, block.y + d.dy, block.z + d.dz);
  if (!target) return;
  if (target.isAir || target.isLiquid || DRILL_BLACKLIST.has(target.typeId)) return;

  lastAction.set(key, now);
  try {
    block.dimension.runCommand("setblock " + target.x + " " + target.y + " " + target.z + " air destroy");
  } catch (e) {
    // chunk descarregado
  }
}

// ---------------------------------------------------------------------------
// Registro dos componentes customizados (Custom Components V2)
// ---------------------------------------------------------------------------
system.beforeEvents.startup.subscribe(function (init) {
  init.blockComponentRegistry.registerCustomComponent("create:machine", {
    onTick: function (event) {
      try {
        const block = event.block;
        const part = PARTS[block.typeId];
        if (!part) return;
        if (part.kind === "source") {
          const cur = netOf.get(keyOfBlock(block));
          if (!cur || system.currentTick - cur.tick >= NET_FRESH_TICKS) buildNetwork(block);
        } else if (part.kind === "consumer") {
          if (isPowered(block)) part.run(block);
        }
      } catch (e) {
        // bloco inválido ou chunk descarregado
      }
    },
  });

  init.blockComponentRegistry.registerCustomComponent("create:drill_facing", {
    beforeOnPlayerPlace: function (event) {
      const player = event.player;
      if (!player) return;
      const v = player.getViewDirection();
      let facing;
      if (Math.abs(v.x) > Math.abs(v.z)) facing = v.x > 0 ? "east" : "west";
      else facing = v.z > 0 ? "south" : "north";
      event.permutationToPlace = event.permutationToPlace.withState("create:facing", facing);
    },
  });
});

// ---------------------------------------------------------------------------
// Interação: manivela e chave inglesa
// ---------------------------------------------------------------------------
function describeBlock(block) {
  const part = PARTS[block.typeId];
  if (!part) return undefined;
  const net = currentNet(block);
  if (!net) return "§7Rede parada (sem fonte ativa)";
  if (net.jammed) return "§cEngrenagens travadas";
  if (net.active === 0) return "§7Rede parada (sem fonte ativa)";
  const su = function (v) {
    return Math.round(v * net.rpm);
  };
  let msg = "§eVelocidade:§r " + net.rpm + " RPM  §eEstresse:§r " + su(net.load) + " / " + su(net.capacity) + " SU";
  if (net.load > net.capacity) msg += "  §c(sobrecarga)";
  if (net.truncated) msg += "  §7(rede grande demais, truncada)";
  return msg;
}

world.afterEvents.playerInteractWithBlock.subscribe(function (ev) {
  try {
    const block = ev.block;
    const player = ev.player;

    if (block.typeId === "create:hand_crank") {
      crankUntil.set(keyOfBlock(block), system.currentTick + CRANK_ACTIVE_TICKS);
      buildNetwork(block);
    }

    if (ev.itemStack && ev.itemStack.typeId === "create:wrench" && ev.isFirstEvent !== false) {
      const msg = describeBlock(block);
      if (msg) player.onScreenDisplay.setActionBar(msg);
    }
  } catch (e) {
    // ignora
  }
});

// ---------------------------------------------------------------------------
// Limpeza periódica para o mapa não crescer para sempre
// ---------------------------------------------------------------------------
system.runInterval(function () {
  const now = system.currentTick;
  for (const [k, net] of netOf) {
    if (now - net.tick > 400) netOf.delete(k);
  }
  for (const [k, t] of crankUntil) {
    if (now - t > 400) crankUntil.delete(k);
  }
  for (const [k, t] of lastAction) {
    if (now - t > 400) lastAction.delete(k);
  }
}, 600);
