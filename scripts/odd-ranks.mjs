// Regenerate the 12 rank rows in IMark/Research/OddRank.lean.
// With a path argument, compare each row with that source file.
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'

const source = process.argv[2] && readFileSync(process.argv[2], 'utf8')
const open = n => n % 2 === 1 && (n % 3 !== 0 || (n % 9 === 0 && n % 27 !== 0))
let count = 0
for (let y = 1; y < 108; y += 4) {
  if (y % 3 === 1 || (1+y) % 9 === 0 || (3+y) % 9 === 0 || (3*y+1) % 9 === 0) continue
  // Entry j corresponds to heap 2*j. A forced zero at j shuts 2*j.
  let ranks = Array.from({length:54}, (_, j) => open(j) ? 0 : Infinity)
  for (let r = 1; r <= 11; ++r) {
    const next = ranks.slice()
    for (let j = 0; j < 54; ++j) {
      if (Number.isFinite(ranks[j])) continue
      for (const p of [1, y]) {
        if (open((2*j+108-p) % 108) &&
            ranks[((2*j+216-p-1) % 108)/2] < r &&
            ranks[((2*j+216-p-y) % 108)/2] < r) next[j] = r
      }
    }
    ranks = next
  }
  assert.ok(ranks.every(Number.isFinite))
  const word = ranks.reverse().map(x => x.toString(16)).join('')
  const row = '  | ' + y + ' => 0x' + word
  console.log(row)
  if (source !== undefined) assert.ok(source.includes(row), 'unmatched row for y = ' + y)
  ++count
}
assert.equal(count, 12)
