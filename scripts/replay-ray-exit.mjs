// Independent replay of the affine clauses in RayExitAdvance, RayExitBack and RayExitGateBook.
// Run with node scripts/replay-ray-exit.mjs. No solver or dependencies are used.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const mask = x => x % 5 === 0 || x % 5 === 2 || x % 10 === 8
const legalEnd = x => x % 10 === 7 || x % 30 === 28
const point = (a, b) => {
  assert(Number.isSafeInteger(a) && a > 0)
  assert(Number.isSafeInteger(b) && b >= 0 && b < 10_000_000)
  return 10_000_000 * a + b
}

function premise(hint, db, mode, d, r, secondary) {
  const s = d + r
  if (hint === '1') return [point(d, s)]
  if (hint === '9') {
    assert.equal(mode, 'Reject')
    return [secondary]
  }
  if (/^\d+$/.test(hint)) {
    const index = Number(hint) / 8
    assert(Number.isInteger(index) && index < db.length)
    return db[index]
  }
  const match = /^atHeap (\d+) (\d+) ([2-7])$/.exec(hint)
  assert(match, hint)
  const [a, b, tag] = match.slice(1).map(Number)
  const p = point(a, b)
  if (tag === 7) {
    assert(a % 5 === 0 && (b % 5 === 0 || b % 5 === 2) ||
      a % 10 === 0 && b % 10 === 8)
    if (mode === 'Reject') {
      assert(d <= a && s < b && a <= 4 * d && b <= 4 * s + 20)
    } else if (mode === 'Advance') {
      assert(d <= a && s < b && a <= 6 * d && b <= 6 * s)
    } else {
      assert(a <= d && b < s)
      assert(d <= 3 * a && s <= 3 * b + 4 ||
        d % 30 === 0 && r % 30 === 18 && d <= 3 * a && s <= 3 * b + 54 ||
        d === 360 && r === 48 && d === 4 * a && s === 4 * b + 20 ||
        d === 360 && r === 228 && d === 4 * a && s + 40 === 4 * b)
    }
    return [-p]
  }
  assert(b > 4)
  if (tag === 2 || tag === 3) return [-p, -point(a, b - (tag === 2 ? 1 : 4))]
  if (tag === 4 || tag === 5) {
    const div = tag - 2
    assert(a % div === 0 && b % div === 0)
    return [-p, -point(a / div, b / div)]
  }
  assert(tag === 6 && a % 6 === 0)
  const choices = [p, point(a, b - 1), point(a, b - 4)]
  for (const div of [2, 3]) {
    if (b % div === 0) choices.push(point(a / div, b / div))
  }
  return choices
}

function replay(mode) {
  const forward = mode === 'Advance'
  const gate = mode === 'Reject'
  const file = 'RayExit' + (gate ? 'GateBook' : mode)
  const src = readFileSync(new URL('../IMark/Research/' + file + '.lean', import.meta.url), 'utf8')
  const groups = /private def steps([\dx]+) : List Step := \[([\s\S]*?)\]\s+(?:private )?theorem (\w+) : (Advance|Back|Reject) ([\d ]+)(true|false)? :=\s+sound \(data := steps\1\) \(by decide \+kernel\)/g
  const cases = []
  let rows = 0
  let hints = 0
  for (const [, key, text, name, type, args, polarity] of src.matchAll(groups)) {
    assert.equal(type, mode)
    const [d, r, a, b] = (forward ? '30 ' + args : args).trim().split(' ').map(Number)
    const secondary = gate ? point(a, b) * (polarity === 'true' ? 1 : -1) : null
    if (gate) {
      assert(['true', 'false'].includes(polarity))
      assert.equal(key, String(cases.length))
      const expected = [
        ...[7, 17, 27].flatMap(r => [2, 5, 7].map(delta => [30, r, point(30, 30 + r - delta)])),
        [120, 28, -point(30, 37)], [120, 28, -point(40, 48)],
        ...[3, 6, 8].map(delta => [120, 28, point(120, 148 - delta)]),
        [60, 58, point(60, 118)], [120, 88, point(120, 208)], [90, 57, point(90, 147)]
      ]
      assert.deepEqual([d, r, secondary], expected[Number(key)])
    } else {
      assert.equal(name, 'at' + key)
      assert.equal(key, forward ? String(r) : d + 'x' + r)
    }
    assert(r >= 0 && r < d && d % 30 === 0 && 360 % d === 0 && mask(r))
    cases.push([d, r])
    const db = []
    const pair = /\(\[([\d,\s]*)\],\[([\s\S]*?)\]\)/g
    assert(/^[\s,]*$/.test(text.replace(pair, '')))
    for (const [, learned, program] of text.matchAll(pair)) {
      const clause = learned.trim() ? learned.split(',').map(Number).map(n =>
        Math.floor(n / 2) * (n % 2 === 0 ? 1 : -1)) : []
      const blocked = new Set(clause)
      let conflict = false
      for (const hint of program.split(',').map(x => x.trim())) {
        assert(!conflict, 'unused hint')
        const open = premise(hint, db, mode, d, r, secondary).filter(x => !blocked.has(x))
        assert(open.length <= 1, 'non-unit premise')
        if (open.length === 0) conflict = true
        else blocked.add(-open[0])
        hints++
      }
      assert(conflict, 'no contradiction for ' + key)
      db.unshift(clause)
      rows++
    }
    assert.deepEqual(db[0], [])
  }
  assert.equal(cases.length, gate ? 17 : forward ? 11 : 24)
  if (!gate) for (let x = 0; x < 360; x++) {
    const covered = cases.some(([d, r]) => x % d === r)
    assert.equal(covered, mask(x) && (!forward || !legalEnd(x)), 'residue ' + x)
  }
  return { file, cases: cases.length, rows, hints }
}

for (const mode of ['Advance', 'Back', 'Reject']) console.log(replay(mode))

// Compare the six-layer first alert with direct play, using only P/3 < y ≤ P
// as input to the alert function.
const allowed = (read, x) => !read(x - 1) && !read(x - 4) &&
  (x % 2 !== 0 || !read(x / 2)) && (x % 3 !== 0 || !read(x / 3))

function firstAlert(p, tape) {
  const layer = (k, x) => {
    if (x <= p) {
      assert(3 * x > p)
      return tape(x)
    }
    return k > 0 && !mask(x) && allowed(y => layer(k - 1, y), x)
  }
  for (let x = p + 1; x <= 4 * p + 20; x++) {
    if (mask(x) && (x <= 3 * p + 4 ||
      x % 30 === 18 && x <= 3 * p + 54 ||
      x % 360 === 48 || x % 360 === 228 && x + 40 <= 4 * p) &&
      allowed(y => layer(5, y), x)) return x
  }
  return null
}

const real = [true, false, true, false]
const loss = i => real[i]
for (let x = 4; x <= 40_020; x++) real.push(allowed(loss, x))
for (let p = 10; p <= 10_000; p++) {
  let x = p + 1
  while (x <= 4 * p + 20 && !(mask(x) && loss(x))) x++
  assert.equal(firstAlert(p, loss), x <= 4 * p + 20 ? x : null)
}
assert.equal(firstAlert(118, loss), 128)
assert.equal(firstAlert(118, i => i === 118 || i % 5 === 1 || i % 5 === 4), null)
console.log('First alert checked against direct play for 10 ≤ P ≤ 10000. At P=118 the first return is 128.')
