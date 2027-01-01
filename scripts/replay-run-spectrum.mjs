// Recompute the 24 maximal runs on heaps 6n+5. No solver or Lean data required.
import assert from 'node:assert/strict'

// [smaller subtraction, losing flag, exact run length, first sample index]
const examples = [
  [1, 0, 1, 148756],
  [1, 0, 2, 148745],
  [1, 0, 3, 148892],
  [1, 0, 4, 148748],
  [1, 0, 5, 102782],
  [1, 0, 6, 102791],
  [1, 0, 7, 148865],
  [1, 0, 8, 1125569901],
  [1, 0, 9, 2105085],
  [1, 1, 1, 148747],
  [1, 1, 2, 148855],
  [2, 0, 1, 29730],
  [2, 0, 2, 29695],
  [2, 0, 3, 29660],
  [2, 0, 4, 29732],
  [2, 0, 5, 315248],
  [2, 0, 6, 81383],
  [2, 1, 1, 29731],
  [2, 1, 2, 29658],
  [2, 1, 3, 29697],
  [2, 1, 4, 29717],
  [2, 1, 5, 315157],
  [2, 1, 6, 29777],
  [2, 1, 7, 87146276884]
]

function outcomes(u) {
  const v = 5 - u, states = 1 << v
  const move = (s, blocked) => {
    const z = Number(!blocked && !(s & (1 << (u-1))) && !(s & (1 << (v-1))))
    return ((s << 1) | z) & (states-1)
  }
  const first = new Uint8Array(65536)
  first[0] = 1
  for (let n = 1; n < first.length; n++) {
    first[n] = Number(!((n >= u && first[n-u]) || (n >= v && first[n-v]) ||
        (n % 2 === 0 && first[n/2]) || (n % 3 === 0 && first[n/3])))
  }
  const windows = new Map()
  const half = n => Math.floor(n/2), third = n => Math.floor(n/3)

  // Return an exact reader on [lo, hi]. At a large heap we know the
  // division inputs recursively, then let every possible incoming state
  // traverse a longer interval. Agreement eliminates the unknown past.
  function read(lo, hi) {
    assert(Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && 0 <= lo && lo <= hi)
    if (hi < first.length) return n => first[n]
    const cached = windows.get(hi)
    if (cached && cached.lo <= lo) return cached.get
    for (let width = 128; ; width *= 2) {
      const start = Math.max(0, lo - width)
      const a = read(half(start), half(hi))
      const b = read(third(start), third(hi))
      const gate = n => (n % 2 === 0 && a(n/2)) || (n % 3 === 0 && b(n/3))
      let s
      if (start === 0) {
        // The exact opening uses zero for nonexistent predecessors.
        s = 0
      } else {
        const possible = Array.from({length: states}, (_, j) => j)
        let size = states
        for (let n = start; n < lo && size > 0; ++n) {
          const blocked = gate(n)
          let used = 0, next = 0
          for (let j = 0; j < size; ++j) {
            const x = move(possible[j], blocked)
            if (!(used & (1 << x))) {
              used |= 1 << x
              possible[next++] = x
            }
          }
          size = next
        }
        if (size !== 1) continue
        s = possible[0]
      }
      const bits = new Uint8Array(hi - lo + 1)
      for (let n = start === 0 ? 0 : lo; n <= hi; ++n) {
        s = move(s, n !== 0 && gate(n))
        if (n >= lo) bits[n-lo] = s & 1
      }
      const get = n => {
        assert(lo <= n && n <= hi)
        return bits[n-lo]
      }
      windows.set(hi, {lo, get})
      return get
    }
  }
  return read
}

for (const u of [1,2]) {
  const read = outcomes(u), maxima = u === 1 ? [9,2] : [6,7]
  for (const z of [0,1]) {
    const items = examples.filter(([s,l]) => s === u && z === l)
    assert.deepEqual(items.map(x => x[2]), Array.from({length: maxima[z]}, (_,i) => i+1))
    for (const [,,length,n] of items) {
      const left = 6*n-1
      const get = read(left, left + 6*(length+1))
      const bits = Array.from({length:length+2}, (_,i) => get(left + 6*i))
      assert.deepEqual(bits, [1-z,...Array(length).fill(z),1-z])
      if (n > 1e9) console.log({u,n,firstHeap:6*n+5,withNeighbours:bits.join('')})
    }
  }
}
console.log('All 24 witnesses include both opposite-colour neighbours.')
