// Run with node replay-rays.mjs. This file reads no external data.
import assert from 'node:assert/strict'

function game(u) {
  const v = 5-u
  const count = 2**v
  const yes = 2**count - 1
  const Word = v === 4 ? Uint16Array : Uint8Array
  const seed = v === 4 ? [0xff00, 0xf0f0, 0xcccc, 0xaaaa] : [0xf0, 0xcc, 0xaa]
  const cache = new Map()

  // Bit q of a word is the zero indicator for the trace whose initial
  // indicators are the binary digits of q, oldest first. The true game
  // is one of these traces. A word equal to 0 or yes is independent of q.
  const base = new Word(100_000)
  base[0] = yes
  for (let i = 1; i < base.length; ++i) {
    const blocked = (i >= u && base[i-u]) || (i >= v && base[i-v]) ||
      (i % 2 === 0 && base[i/2]) || (i % 3 === 0 && base[i/3])
    base[i] = blocked ? 0 : yes
  }
  const small = { from: 0n, at: 0n, bits: base }

  // Each request strictly decreases t. Only the certified suffix
  // [at,t] of the returned interval can be used by a caller.
  function exact(t, width) {
    assert(width >= 1 && BigInt(width) <= t + 1n)
    if (t < BigInt(base.length)) return small
    const old = cache.get(t)
    const at = t + 1n - BigInt(width)
    if (old && old.at <= at) return old
    for (let padding = 240n; ; padding *= 2n) {
      const from = at > padding ? (at - padding) / 6n * 6n : 0n
      const bits = evaluate(from, t)
      let first = bits.length
      while (first && (bits[first-1] === 0 || bits[first-1] === yes)) --first
      const certified = from + BigInt(first)
      if (certified <= at) {
        const result = { from, at: certified, bits }
        cache.set(t, result)
        return result
      }
      assert(from > 0n)
    }
  }

  // Only small differences of heap indices are converted to Number.
  function evaluate(from, t, gate) {
    const n = Number(t - from + 1n)
    assert(Number.isSafeInteger(n) && n >= v)
    const half = exact(t/2n, Number(t/2n - from/2n + 1n))
    const third = exact(t/3n, Number(t/3n - from/3n + 1n))
    assert(half.at <= from/2n && third.at <= from/3n)
    const a = Number(from/2n - half.from), b = Number(from/3n - third.from)
    const p = Number(from % 2n), q = Number(from % 3n)
    assert(a >= 0 && a + Math.floor((n-1+p)/2) < half.bits.length)
    assert(b >= 0 && b + Math.floor((n-1+q)/3) < third.bits.length)
    const bits = new Word(n)
    const initial = from === 0n
    if (initial) bits[0] = yes
    else bits.set(seed)
    for (let i = initial ? 1 : (gate ? 0 : v); i < n; ++i) {
      const h = (p+i) % 2 === 0 ? half.bits[a + (p+i)/2] : 0
      const d = (q+i) % 3 === 0 ? third.bits[b + (q+i)/3] : 0
      if (gate) gate[i] = h | d
      if (initial || i >= v) {
        const x = i >= u ? bits[i-u] : 0
        const y = i >= v ? bits[i-v] : 0
        bits[i] = yes ^ (x | y | h | d)
      }
    }
    return bits
  }
  return { v, count, yes, Word, seed, cache, exact, evaluate }
}

// Two histories are equivalent if every possible continuation gives
// the same future output bits. Refine by the two one-letter responses
// until the partition stops changing. Four-bit inputs are restricted
// to the histories without adjacent one bits, as in the phase theorem.
function phases(u) {
  const v = 5-u, size = 1 << v, taps = (1 << (u-1)) | (1 << (v-1))
  const valid = Array.from({length: size}, (_, i) => i)
    .filter(i => v === 3 || !(i & (i >> 1)))
  const next = (i, b) => ((i << 1) & (size-1)) | Number(!(b || (i & taps)))
  let part = new Array(size).fill(0)
  for (;;) {
    const classes = new Map(), refined = new Array(size).fill(0)
    for (const i of valid) {
      const signature = [0,1].map(b => {
        const j = next(i,b)
        assert(valid.includes(j))
        return 2*part[j] + (j & 1)
      }).join(',')
      if (!classes.has(signature)) classes.set(signature, classes.size)
      refined[i] = classes.get(signature)
    }
    if (valid.every(i => refined[i] === part[i])) break
    part = refined
  }
  const count = new Set(valid.map(i => part[i])).size
  assert.equal(count, u === 1 ? 7 : 5)
  const all = (1 << count)-1
  const table = [new Uint8Array(all+1), new Uint8Array(all+1)]
  for (const b of [0,1]) {
    for (let mask = 1; mask <= all; ++mask) {
      for (const i of valid) {
        if (mask & (1 << part[i])) table[b][mask] |= 1 << part[next(i,b)]
      }
    }
  }
  return { table, all }
}

// Any superword of a resetting word also resets. Find the first
// reset starting at v-1, then search again from v. For each endpoint
// strip off the longest possible prefix. The two remaining words are
// minimal and no minimal reset can start strictly between them.
function resetPair(u, gate, length) {
  const v = 5-u
  const {table, all} = phases(u)
  function first(start, stop = gate.length) {
    let set = all
    for (let i = start; i < stop; ++i) {
      set = table[Number(gate[i] !== 0)][set]
      assert(set)
      if (!(set & (set-1))) return i
    }
    return -1
  }
  function minimal(start) {
    const end = first(start)
    assert(end >= start)
    let at = end
    while (at > start && first(at, end+1) < 0) --at
    const word = Array.from(gate.slice(at,end+1), b => Number(b !== 0)).join('')
    return { at, end, word }
  }
  const left = minimal(v-1), right = minimal(v)
  assert.equal(left.at, v-1)
  assert.equal(right.end-v+1, length - Number(u === 1))
  assert.equal(right.at-left.at, length-(u === 1 ? 20 : 2))
  return {left, right}
}

function replay(u, start, length, expectedSeed, previousTime, groups, itinerary, counts) {
  const { v, count, yes, Word, seed, cache, exact, evaluate } = game(u)
  const last = start + BigInt(length-1)
  const end = last + BigInt(v)
  const gate = new Word(length+v)
  const result = evaluate(start, end, gate)
  const reality = exact(end, length+v)
  const at = Number(start - reality.from)
  const odd = seed[v-1], even = yes ^ odd

  // Check the complete true trace and the first synchronization times
  // for the two classes having a fixed newest initial indicator.
  let actualSeed = 0, evenTime = 0, oddTime = 0
  for (let i = 0; i < v; ++i) actualSeed = 2*actualSeed + Number(reality.bits[at+i] === yes)
  assert.equal(actualSeed, expectedSeed)
  for (let i = 0; i < result.length; ++i) {
    const r = result[i]
    assert.equal((r >> actualSeed) & 1, Number(reality.bits[at+i] === yes))
    if ((r & even) !== 0 && (r & even) !== even) evenTime = i+1
    if ((r & odd) !== 0 && (r & odd) !== odd) oddTime = i+1
  }
  assert.deepEqual([evenTime, oddTime], groups)
  assert.equal(result[length-1], even)
  assert(result.slice(length).every(x => x === 0 || x === yes))

  // One heap earlier, the first update reads gate[v-1]. After v
  // consecutive constant words, no further disagreement is possible.
  const prev = new Word(previousTime+v)
  prev.set(seed)
  for (let i = v; i < prev.length; ++i) {
    prev[i] = yes ^ (prev[i-u] | prev[i-v] | gate[i-1])
  }
  assert(prev[previousTime-1] !== 0 && prev[previousTime-1] !== yes)
  assert(prev.slice(previousTime).every(x => x === 0 || x === yes))

  // Verify each path edge for all histories ending in a true bit.
  let vertex = v-1
  const hops = {}
  const taps = 2**(u-1) | 2**(v-1)
  assert.equal(gate[vertex], yes)
  for (const [distance, repetitions] of itinerary) {
    for (let r = 0; r < repetitions; ++r) {
      assert(vertex+distance < length)
      if (u === 2 && distance === 4) assert.equal(gate[vertex+1], yes)
      if (u === 2 && distance === 6) assert.equal(gate[vertex+4], yes)
      for (let initial = 1; initial < count; initial += 2) {
        let state = initial
        for (let j = 1; j <= distance; ++j) {
          state = (2*state % count) + Number(!(gate[vertex+j] || (state & taps)))
        }
        assert.equal(state & 1, 1)
      }
      vertex += distance
      assert.equal(gate[vertex], 0)
      assert.equal(result[vertex], odd)
      hops[distance] = (hops[distance] ?? 0)+1
    }
  }
  assert(vertex+v === length-1 || vertex+u === length-1)
  assert.deepEqual(hops, counts)
  const words = resetPair(u, gate, length)
  console.log({ u, v, start, last, length, actualSeed, previousTime, groups, hops, words,
    terminalMask: '0x'+result[length-1].toString(16), quotientRows: cache.size-1 })
}

const A = 3n**79n / 64n
replay(1, A - 219_353n, 3_694_346, 2, 7, [6,6],
  [[8,1], [5,738_866]], {5:738_866, 8:1})
const B = 5n * 2n**63n * 3n**92n
replay(2, B - 2_204_474n, 3_149_506, 0, 11, [10,7],
  [[5,1], [6,1], [5,629_894], [4,1], [5,3]], {4:1, 5:629_898, 6:1})
replay(2, 3n*B - 2_300_981n, 3_926_101, 4, 11, [10,2],
  [[5,1], [6,1], [5,785_217]], {5:785_218, 6:1})
