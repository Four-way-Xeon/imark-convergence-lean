// Check the ten finite history tests independently of Lean.
// From the project root run node scripts/replay-transfer-history.mjs with Node.js 22+.
// Read-only. The input paths are relative to this script. No solver or packages are needed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const source = readFileSync(new URL('../IMark/Research/Transfer14ObservationProfile.lean', import.meta.url), 'utf8')
const words = new Map()
for (const [, key, literal] of source.matchAll(/def (\w+Word) : Nat :=\s+(0x[0-9a-f]+)/g)) {
  words.set(key, BigInt(literal).toString(2).split('').reverse().map(Number))
}
assert.equal(words.size, 2)

// The heap at offset -t is written in slot t. Appending four guessed
// bits beyond the far boundary covers all possible subtraction histories.
function check(length, incoming, required, promised, target) {
  const end = 2 * length + 1
  assert(Math.max(required, promised) <= end)
  const read = t => incoming[t-1] ?? 0
  let survivors = 0
  for (let seed = 0; seed < 16; seed++) {
    const bits = new Uint8Array(end + 5)
    for (let i = 0; i < 4; i++) bits[end+1+i] = (seed >> i) & 1
    for (let t = end; t > 0; t--) {
      const gate = (t % 2 === 0 && read(t/2)) || (t % 3 === 0 && read(t/3))
      bits[t] = Number(!gate && !bits[t+1] && !bits[t+4])
    }
    const fits = n => bits.subarray(1, n+1).every((b, i) => b === (target[i] ?? 0))
    if (fits(required)) {
      survivors++
      assert(fits(promised))
    }
  }
  assert(survivors > 0)
  return survivors
}

let tests = 0
const declarations = /theorem (\w+)\s*:\s*Check\s+(\d+) (\w+)\s+(\d+)\s+(\d+) (\w+)\s*:=/g
for (const [, name, l, v, r, t, w] of source.matchAll(declarations)) {
  const n = check(Number(l), words.get(v), Number(r), Number(t), words.get(w))
  console.log(name, l, '->', t, 'bits verified,', n, 'of 16 initial histories compatible')
  tests++
}
assert.equal(tests, 10)
