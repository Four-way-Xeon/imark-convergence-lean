// Independent verification of the nine odd-ray start certificates.
// Run with node scripts/replay-ray-birth.mjs in the repository root.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

// These are bounds on 18*y - s*x, indexed by the numerator s.
const errors = new Map([
  [3, [-126, 54]], [4, [-186, 174]], [6, [-126, 414]], [8, [-126, 294]],
  [9, [-306, 234]], [12, [-486, 594]], [16, [-126, 234]], [18, [-486, 774]],
  [24, [-306, 594]], [36, [-1026, 774]], [48, [-306, 414]], [72, [-846, 594]]
])
const slots = [...errors].reduce((sum, [s, [l, u]]) => sum + 1 + Math.floor((u - l) / (60 * s)), 0)
assert.equal(slots, 18)

function point(a, b) {
  assert(Number.isSafeInteger(a) && Number.isSafeInteger(b))
  assert(a > 0 && b >= 0 && b < 10_000_000)
  assert(Number.isSafeInteger(10_000_000 * a + b))
  return 10_000_000 * a + b
}

function premise(key, r, db) {
  const x = 540 + r
  if (key === 1) return [point(540, x)]
  const op = key % 8
  if (op === 0) {
    assert(key / 8 < db.length)
    return db[key / 8]
  }
  const id = Math.floor(key / 8)
  const a = Math.floor(id / 10_000_000)
  const b = id % 10_000_000
  assert.equal(point(a, b), id)
  if (op === 7) {
    assert(a % 30 === 0 && b % 10 === 3 && b >= 4)
    assert(90 <= a && a <= 2160 && x <= 6 * b + 42 && b <= 4 * x + 33)
    const s = a / 30
    assert(errors.has(s) && s * 540 === 18 * a)
    const [low, high] = errors.get(s)
    const delta = 18 * b - s * x
    assert(low <= delta && delta <= high)
    return (b - 4) % 3 === 0 ? [-id, point(a / 3, (b - 4) / 3)] : [-id]
  }
  assert(b > 4)
  if (op === 2 || op === 3) return [-id, -point(a, b - (op === 2 ? 1 : 4))]
  if (op === 4 || op === 5) {
    const d = op - 2
    return [-id, -point(a / d, b / d)]
  }
  assert(op === 6 && a % 6 === 0)
  const moves = [id, point(a, b - 1), point(a, b - 4)]
  for (const d of [2, 3]) if (b % d === 0) moves.push(point(a / d, b / d))
  return moves
}

const numbers = csv => csv.length ? csv.split(',').map(x => {
  assert(/^\d+$/.test(x))
  const n = Number(x)
  assert(Number.isSafeInteger(n))
  return n
}) : []
let rows = 0
let hints = 0
const residues = []
for (const i of [1, 2, 3]) {
  const url = new URL('../IMark/Research/RayBirthBook' + i + '.lean', import.meta.url)
  const src = readFileSync(url, 'utf8')
  const groups = /private def steps(\d+) : List Step := \[([\s\S]*?)\]\s+theorem at\1 : Force \1 := sound \(data := steps\1\) \(by decide \+kernel\)/g
  for (const [, residue, body] of src.matchAll(groups)) {
    const r = Number(residue)
    residues.push(r)
    const db = []
    const pair = /\(\[([\d,]*)\],\[([\d,]*)\]\)/g
    assert(/^[,\s]*$/.test(body.replace(pair, '')))
    for (const [, learned, program] of body.matchAll(pair)) {
      const clause = numbers(learned).map(x => Math.floor(x / 2) * (x % 2 === 0 ? 1 : -1))
      const blocked = new Set(clause)
      let contradiction = false
      for (const hint of numbers(program)) {
        assert(!contradiction)
        const open = premise(hint, r, db).filter(x => !blocked.has(x))
        assert(open.length <= 1)
        if (open.length) blocked.add(-open[0])
        else contradiction = true
        hints++
      }
      assert(contradiction)
      db.unshift(clause)
      rows++
    }
    assert.deepEqual(db[0], [])
  }
}
assert.deepEqual(residues, [0, 60, 120, 180, 240, 300, 360, 420, 480])
console.log({ residues, rows, hints, slots })

// Finite sample check, separate from the universal certificate replay.
const limit = 1_000_000
const loss = new Uint8Array(3 * limit + 4)
loss[0] = 1
loss[2] = 1
for (let x = 4; x < loss.length; x++) {
  loss[x] = !(loss[x-1] || loss[x-4] ||
    (x % 2 === 0 && loss[x/2]) || (x % 3 === 0 && loss[x/3]))
}
const mark = x => x % 10 === 3 && loss[x] === 1
const rise = x => mark(x) && ((x - 4) % 3 !== 0 || !loss[(x - 4) / 3])
let nMarks = 0
let nStarts = 0
let nStops = 0
let nShell = 0
const sample = []
for (let n = 0; n <= limit; n++) {
  assert.equal(nStarts, nStops + nShell)
  if ([100, 1000, 10000, 100000, limit].includes(n)) {
    sample.push({ N: n, 'marks < N': nMarks, 'starts < 3N+4': nStarts,
      'stops < N': nStops, 'marks in [N,3N+4)': nShell })
  }
  if (n === limit) break
  if (mark(n)) {
    nMarks++
    nShell--
    assert.equal(loss[3*n+4], 1 - loss[3*n+3])
    nStops += loss[3*n+3]
  }
  for (let x = 3*n+4; x < 3*n+7; x++) {
    nShell += Number(mark(x))
    nStarts += Number(rise(x))
  }
}
console.table(sample)
