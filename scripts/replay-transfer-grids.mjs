// Check the four finite grids from their published bits, with arbitrary boundary rows.
// From the project root run node scripts/replay-transfer-grids.mjs with Node.js 22+.
// Read-only. The input paths are relative to this script. No solver or packages are needed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

// State bit zero is the newest zero indicator. An update shifts in one new bit.
// Follow the set of all initial states until it becomes a singleton.
function syncTime(u, v, blocked, limit) {
  const mask = (1 << v) - 1
  const moves = (1 << (v - 1)) | (1 << (u - 1))
  const full = (1 << (mask + 1)) - 1
  const update = [new Uint16Array(full + 1), new Uint16Array(full + 1)]
  for (let s = 1; s <= full; s++) {
    const t = s & (s - 1)
    const state = 31 - Math.clz32(s ^ t)
    const next = (state << 1) & mask
    update[0][s] = update[0][t] | (1 << (next + Number(!(state & moves))))
    update[1][s] = update[1][t] | (1 << next)
  }
  let worst = 0
  for (let start = 0; start < blocked.length; start++) {
    let s = full, n = 0
    while (s & (s - 1)) {
      assert(n < limit, 'failed to synchronize')
      s = update[blocked[(start + v + n) % blocked.length]][s]
      n++
    }
    worst = Math.max(worst, n)
  }
  return worst
}

function check(paired, u) {
  const v = 5 - u
  const name = 'Transfer14Periodic' + (paired ? 'Pair' : '') + 'Examples'
  const source = readFileSync(new URL('../IMark/Research/' + name + '.lean', import.meta.url), 'utf8')
  const table = source.split('namespace Game' + u + v)[1].split('private def times')[0]
  const bits = []
  for (const [, id, code] of table.matchAll(/\|\s*(\d+)\s*=>\s*(0x[0-9a-f]+)/g)) {
    const r = Number(id)
    const length = r === 24 ? 6480 : 6480 / (2 ** Math.floor(r/5) * 3 ** (r%5))
    const x = BigInt(code)
    assert.equal(x >> BigInt(length), 0n)
    bits[r] = Uint8Array.from({length}, (_, i) => Number((x >> BigInt(i)) & 1n))
  }
  assert.equal(bits.length, paired ? 24 : 25)
  const missing = new Map([[0, [u, v]], [5, [0, (2*u)%5]], [1, [0]],
                           [10, [(3*u)%5]], [6, [(2*u)%5]]])
  const synced = []
  for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) {
    const r = 5*i+j
    const size = bits[r].length
    assert.equal(size, 2 * bits[r+5].length)
    assert.equal(size, 3 * bits[r+1].length)
    const blocked = Uint8Array.from({length: size}, (_, n) =>
      (n % 2 === 0 && bits[r+5][n/2]) || (n % 3 === 0 && bits[r+1][n/3]))
    const traces = r === 0 && !paired ? [bits[0], bits[24]] : [bits[r]]
    for (const play of traces) {
      const hits = [0, 0, 0, 0, 0], gates = [0, 0, 0, 0, 0]
      for (let n = 0; n < size; n++) {
        const expected = !(blocked[n] || play[(n+size-u)%size] || play[(n+size-v)%size])
        assert.equal(play[n], Number(expected))
        hits[n%5] += play[n]
        gates[n%5] += blocked[n]
      }
      for (let k = 0; k < 5; k++) {
        if (paired) {
          assert.equal(hits[k] === 0, !!missing.get(r)?.includes(k))
          assert.equal(hits[k] === size/5, (r === 0 && k === 0) || (r === 5 && k === u))
          assert(hits[k] || hits[(k+u)%5])
        } else {
          assert(hits[k] && gates[k])
        }
      }
    }
    if (paired || r !== 0) {
      synced.push(syncTime(u, v, blocked, paired ? 6700 : 4000))
    } else {
      assert.notEqual(bits[0][0], bits[24][0])
      for (let a = 0; a < size; a++) {
        let split = false
        for (let t = 0; t < v; t++) {
          const n = (a+t)%size
          if (bits[0][n] !== bits[24][n]) split = true
        }
        assert(split)
      }
    }
  }
  console.log(name, u, v, synced.length, 'rows synchronized, worst update count',
              Math.max(...synced), paired ? 'two full lanes' : 'top split verified')
}

for (const paired of [false, true]) for (const u of [1, 2]) check(paired, u)
