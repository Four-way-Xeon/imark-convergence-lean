// Regenerate the compact base-six certificate from the game and nine
// suffixes, then compare it byte-for-byte as an integer with the Lean data.
// Usage from the repository root: node .\scripts\replay-ray-digits.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const alphabet = [0, 1, 2, 3, 4, 5];
const endings = [[0, 0], [1, 0], [2, 18], [1, 3], [2, 6],
  [2, 12], [2, 9], [2, 27], [3, 18]];

// True loss indicator for the finite prefixes used to generate the table.
const loss = new Uint8Array(130000);
loss[0] = 1;
for (let n = 1; n < loss.length; n++) {
  loss[n] = Number(!(n >= 3 && loss[n - 3] || n >= 15 && loss[n - 15] ||
    n % 2 === 0 && loss[n / 2] || n % 3 === 0 && loss[n / 3]));
}

function signature(n) {
  return endings.map(([k, r]) => {
    const x = 6 ** k * n + r;
    assert.ok(x < loss.length);
    return loss[x];
  }).join("");
}

// Assign states by breadth-first traversal from the empty prefix.
function graph(key, limit) {
  const representatives = [];
  const ids = new Map();
  const rows = [];
  function get(n) {
    const label = key(n);
    if (!ids.has(label)) {
      assert.ok(ids.size < limit);
      ids.set(label, representatives.length);
      representatives.push(n);
    }
    return ids.get(label);
  }
  get(0);
  for (let i = 0; i < representatives.length; i++) {
    rows.push(alphabet.map(d => get(6 * representatives[i] + d)));
  }
  assert.equal(rows.length, limit);
  return { representatives, rows };
}

const machine = graph(signature, 29);
const outputs = machine.representatives.map(n => loss[n]);
function state(n) {
  return n <= 0 ? 0 : machine.rows[state(Math.floor(n / 6))][n % 6];
}
for (let n = 0; n < loss.length; n++) assert.equal(outputs[state(n)], loss[n]);

function history(n) {
  return [state(n), state(n - 1), state(n - 2), state(n - 3),
    state(Math.floor(n / 2)), state(Math.floor(n / 3)), n % 6, Math.min(n, 3)];
}
const histories = graph(n => history(n).join(","), 349);

function pack(xs, width) {
  const bits = BigInt(width);
  return xs.reduceRight((acc, n) => {
    const v = BigInt(n);
    assert.ok(0n <= v && v < (1n << bits));
    return (acc << bits) + v;
  }, 0n);
}
const entries = histories.representatives.map((n, i) => {
  const row = history(n);
  return pack(row.slice(0, 6), 5) + (BigInt(row[6]) << 30n) +
    (BigInt(row[7]) << 33n) + (pack(histories.rows[i], 9) << 35n);
});
function check(file, name, actual) {
  const path = new URL(`../IMark/Research/RaySix${file}.lean`, import.meta.url);
  const line = readFileSync(path, "utf8").split("\n").find(x => x.includes(`def ${name} `));
  assert.ok(line, name);
  const match = line.match(/0x[0-9a-f]+/i);
  assert.ok(match, name);
  assert.equal(actual, BigInt(match[0]), name);
}
check("Machine", "delta", pack(machine.rows.flat(), 5));
check("Machine", "loss", pack(outputs, 1));
check("Digits", "prefixAt", pack(machine.representatives.slice(1), 7));
check("Book", "bank", pack(entries, 89));
console.table(machine.rows.map((row, i) => ({
  prefix: machine.representatives[i], loss: outputs[i], ...row,
})));
console.log("Matched all 29 states, 349 histories and 2094 certified transitions.");
