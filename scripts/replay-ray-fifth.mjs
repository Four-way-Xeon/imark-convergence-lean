// Recover the finite data for RayFifth*.lean and replay the exact times.
// No dependencies beyond Node.js. Kernel proofs are independent of this
// script and cover all exponents and all d = 1 (mod 5), d > 1.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const range = n => Array.from({ length: n }, (_, i) => i);
const pack = (xs, bits) => xs.reduceRight((n, x) => {
  assert.ok(BigInt(x) >= 0n && BigInt(x) < 1n << BigInt(bits));
  return (n << BigInt(bits)) + BigInt(x);
}, 0n);

function mex(x, y, z) {
  let v = 0;
  while (v === x || v === y || v === z) v++;
  return v;
}

function actual(u, d, n) {
  const values = new Uint8Array(n);
  const v = 5 - u;
  for (let i = 0; i < n; i++) {
    values[i] = mex(values[i - v], values[i - u],
      i > 0 && i % d === 0 ? values[i / d] : undefined);
  }
  return values;
}

// A digit state is proposed by a short signature of true outputs.
// The first and second games use bases 16 and (6 or 16) for discovery.
function machine(u, d) {
  const b = u === 2 && d === 6 ? 6 : 16;
  const g = actual(u, b, 100000);
  const suffixes = u === 1 ? [[1, 0], [b, 0], [b, 2], [b * b, 1]]
    : b === 6 ? [[1, 0], [b, 0], [b, 2], [b, 1], [b * b, 1]]
      : [[1, 0], [b, 0], [b, 1], [b, 2]];
  const labels = new Map();
  const reps = [];
  const rows = [];
  function id(n) {
    const key = suffixes.map(([factor, offset]) => {
      const i = n * factor + offset;
      assert.ok(i < g.length);
      return g[i];
    }).join("");
    if (!labels.has(key)) {
      assert.ok(labels.size < 20);
      labels.set(key, labels.size);
      reps.push(n);
    }
    return labels.get(key);
  }
  id(0);
  for (let s = 0; s < reps.length; s++) rows.push(range(b).map(i => id(b * reps[s] + i)));
  const out = reps.map(n => g[n]);
  const child = (s, i) => rows[s][i < 11 ? i : 11 + (i - 11) % 5];
  return { rows, out, child };
}

// Read the memories just before multiples of d. Close the adjacency
// relation under child rows, including the boundary between two rows.
function boundaries(u, d, { rows, out, child }) {
  const g = actual(u, d, 40000);
  const state = new Uint8Array(g.length);
  const before = [0];
  const edges = rows.map(() => new Set());
  for (let i = 1; i < g.length; i++) {
    const q = Math.floor(i / d);
    state[i] = child(state[q], i % d);
    assert.equal(out[state[i]], g[i]);
    edges[state[i - 1]].add(state[i]);
    if (i % d === 0) {
      const digits = g.slice(i - (5 - u), i);
      const code = parseInt(digits.join(""), 4);
      assert.equal(before[state[q]] ?? code, code);
      before[state[q]] = code;
    }
  }
  let changed;
  do {
    changed = false;
    function add(x, y) {
      if (!edges[x].has(y)) changed = true;
      edges[x].add(y);
    }
    for (const s of range(rows.length)) {
      for (const j of range(d === 6 ? 5 : 16)) add(child(s, j), child(s, j + 1));
      for (const r of edges[s]) {
        add(child(s, d - 1), child(r, 0));
        if (d > 6) add(child(s, 15), child(r, 0));
      }
    }
  } while (changed);
  return { before, edges };
}

const pool = new Map();
function memories(u, d, { out, child }) {
  const w = 5 - u;
  const count = 4 ** w;
  const raw = range(count);
  function step(x, gate) {
    const v = mex(x >> (2 * (w - 1)), x >> (2 * (u - 1)) & 3, gate);
    return (4 * x + v) % count;
  }
  const single = [...range(4), undefined].map(g => raw.map(x => step(x, g)));
  const basic = range(4).map(z => raw.map(x => {
    x = step(x, z);
    for (let i = 1; i < d; i++) x = step(x);
    return x;
  }));
  const representatives = [...new Set(basic.flat())];
  const key = x => basic.map(row => row[x]).join(",");
  for (const x of raw) {
    if (!representatives.some(y => key(x) === key(y))) representatives.push(x);
  }
  assert.ok(representatives.length <= 30);
  for (const x of raw) {
    if (representatives.length === 30) break;
    if (!representatives.includes(x)) representatives.push(x);
  }
  const projection = raw.map(x => representatives.includes(x)
    ? representatives.indexOf(x) : representatives.findIndex(y => key(x) === key(y)));
  const id = row => {
    const packed = pack(representatives.map(x => projection[row[x]]), 5);
    if (!pool.has(packed)) pool.set(packed, pool.size);
    return pool.get(packed);
  };
  const indices = [];
  const tables = [];
  let tab = out.map(z => basic[z]);
  for (let p = 0; p < 8; p++) {
    tables.push(tab);
    indices.push(range(20).map(s => id(tab[s] ?? tab[1])));
    tab = tab.map((_, s) => range(d).reduce(
      (r, i) => r.map(x => tab[child(s, i)][x]), raw));
  }
  assert.deepEqual(tab, tables[3]);
  return { single, representatives, projection, indices, first: basic.map(id), step, tables };
}

// Follow the two classes at the last possible disagreement. Tracing
// more than two trips around the five-cycle stabilizes the masks.
function survivors(u, { child }, mem) {
  const { representatives, projection, step, tables } = mem;
  const w = 5 - u;
  const skip = 2 * u - 1;
  const active = child(0, u + skip);
  const level = h => h < 8 ? h : 3 + (h - 3) % 5;
  const jump = (p, s, q) => projection[tables[p][s][representatives[q]]];
  const mask = range(8).map(() => [0, 0]);
  const candidates = range(8).map(() => [new Set(), new Set()]);
  for (let i = 2; i < 25; i++) {
    for (const x of range(30)) {
      let q = x;
      for (let j = u; j < u + skip; j++) q = jump(level(i), child(0, j), q);
      const path = [[level(i), q]];
      for (let k = i - 1; k >= 0; k--) {
        for (let j = 0; j < skip; j++) q = jump(level(k), child(active, j), q);
        path.push([level(k), q]);
      }
      let y = step(representatives[q], 0);
      for (let j = 1; j < w; j++) y = step(y);
      const bit = (y >> (2 * (w - 1))) - 2;
      assert.ok(bit === 0 || bit === 1);
      candidates[level(i)][bit].add(x);
      for (const [p, z] of path) mask[p][bit] |= 1 << z;
    }
  }
  const maxDigit = x => Math.max(...representatives[x].toString(4).split("").map(Number));
  const starts = candidates.map(pair => pair.map(xs =>
    [...xs].sort((a, b) => maxDigit(a) - maxDigit(b))[0] ?? 0));
  return { mask, starts };
}

const variants = [[1, 6], [1, 11], [2, 6], [2, 11]].map(([u, d]) => {
  const m = machine(u, d);
  const b = boundaries(u, d, m);
  const a = memories(u, d, m);
  return { ...m, ...b, ...a, ...survivors(u, m, a) };
});

// Only now read the Lean data. All values above have been regenerated.
function check(module, name, expected) {
  const path = new URL("../IMark/Research/RayFifth" + module + ".lean", import.meta.url);
  const source = readFileSync(path, "utf8").replaceAll("\r", "");
  const body = source.split("private def " + name + " ")[1].split("\n\n")[0].split(":=")[1];
  const literals = body.match(/0x[0-9a-f]+|\d+/gi).map(BigInt);
  assert.deepEqual(literals, expected.flat(Infinity).map(BigInt), name);
}
check("Letters", "rows", variants.map(v => range(20).map(s => pack(v.rows[s] ?? v.rows[1], 5))));
check("Letters", "valueData", variants.map(v => pack(range(20).map(i => v.out[i] ?? v.out[1]), 2)));
check("Letters", "edges", variants.map(v => range(20).map(i =>
  pack(range(20).map(j => Number(v.edges[i]?.has(j) ?? false)), 1))));
check("Values", "previous", variants.map(v =>
  pack(range(20).map(i => v.before[i] ?? v.before[1]), 8)));
check("Memory", "representatives", variants.map(v => pack(v.representatives, 8)));
check("Memory", "projection", variants.map(v => pack(v.projection, 5)));
check("Memory", "transitions", [variants[0], variants[2]].map(v => v.single.map(row => pack(row, 8))));
check("Memory", "maps", [...pool.keys()]);
check("Memory", "indices", variants.map(v => v.indices));
check("Memory", "baseMap", variants.map(v => v.first));
check("Path", "masks", variants.map(v => v.mask));
check("Path", "starts", variants.map(v => v.starts));
console.log("Regenerated all 12 data tables, including " + pool.size + " block maps.");

// Ordinary forward play, independent of the digit and memory tables.
function sample(u, d, h) {
  const w = 5 - u;
  const P = d ** h;
  const a = u * P - w;
  const time = (2 * u - 1) * (P + (P - d) / (d - 1)) + w + 1;
  const end = a + time;
  const g = actual(u, d, end + w);
  const last = new Set();
  const f = new Uint8Array(g.length);
  for (const seed of range(3 ** w)) {
    for (let i = 0; i < w; i++) {
      assert.notEqual((a + i) % d, 0);
      f[a + i] = Math.floor(seed / 3 ** i) % 3;
    }
    for (let n = a + w; n < end + w; n++) {
      f[n] = mex(f[n - w], f[n - u], n % d === 0 ? g[n / d] : undefined);
      if (n === end - 1) last.add(f[n]);
      if (n >= end) assert.equal(f[n], g[n]);
    }
  }
  assert.deepEqual(last, new Set([2, 3]));
  return { u, w, d, h, start: a, time, lastWrong: end - 1, agreement: end };
}

const examples = [];
for (const u of [1, 2]) {
  for (const d of [6, 11, 16, 21]) {
    for (const h of [3, 4]) examples.push(sample(u, d, h));
  }
}
console.table(examples);
