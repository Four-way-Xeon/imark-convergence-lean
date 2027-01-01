// Independent residue-by-residue reconstruction for CongruenceTriple
// and CongruenceLift. Lean computes its certificates internally.
import assert from 'node:assert/strict'

// For each label i < 4, bit i means possible and bit i+4 means
// possibly absent. The initial value 0xe1 forces label zero.
// A missing exact division is absent for every label.
const absent = 0xf0

function propagate(width, step, maxRounds) {
  const initial = Uint8Array.from({ length: width }, (_, r) =>
    r % 3 === 0 ? 0xff : (r % 2 === 1 ? 0xe1 : 0xfe))
  const rows = [initial]
  let errors = new Uint8Array(width).fill(0xf)
  for (let j = 1; j <= maxRounds; ++j) {
    const prev = rows[j-1]
    const h = rows[Math.floor(j/2)]
    const t = rows[Math.floor(j/3)]
    const next = new Uint8Array(width)
    const nextErrors = new Uint8Array(width)
    for (let r = 0; r < width; ++r) {
      const x = (r+width-3) % width
      const y = (r+width-step) % width
      const half = r % 2 ? absent : h[r/2] | h[(r+width)/2]
      const third = r % 3 ? absent : t[r/3] | t[(r+width)/3] | t[(r+2*width)/3]
      const may = (prev[x] | prev[y] | half | third) & 15
      const mayMiss = (prev[x] & prev[y] & half & third) >> 4
      const divMayMiss = (half & third) >> 4
      const earlierErrors = errors[x] | errors[y]
      for (let i = 0; i < 4; ++i) {
        const bit = 1 << i
        const below = bit - 1
        if ((may & below) === below && (mayMiss & bit)) next[r] |= bit
        if ((mayMiss & below) || (may & bit)) next[r] |= bit << 4
      }
      next[r] &= prev[r]
      for (let i = 0; i < 4; ++i) {
        const bit = 1 << i
        const below = bit - 1
        if (((next[r] >> 4) & below) === below && (divMayMiss & bit) &&
            (earlierErrors & (bit | below))) nextErrors[r] |= bit
      }
    }
    rows.push(next)
    errors = nextErrors
    if (errors.every(e => e === 0)) return j
  }
  return null
}

for (const [w, s, first, certified] of [
  [432,99,80,80], [432,387,80,80],
  [1296,171,126,128], [1296,603,128,128], [1296,1035,126,128],
  [1296,27,172,172], [1296,675,132,172],
]) {
  const hit = propagate(w,s,certified)
  assert.equal(hit, first)
  console.log({width:w, step:s, firstEmpty:hit, certified})
}
