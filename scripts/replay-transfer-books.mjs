// Independent replay of the seven resolution books for Eight, Pump and SingleRow.
// From the project root run node scripts/replay-transfer-books.mjs with Node.js 22+.
// Read-only. The input paths are relative to this script. No solver or packages are needed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

// Rebuild the addressed input clauses from the i-Mark zero-bit recurrence.
function premises(family, test) {
  const eight = family === 'FrontEight'
  const row = family === 'BandRow'
  const u = eight ? 1 : Math.floor(test / 10)
  const v = 5 - u
  const offset = eight ? 210 : row ? 90 : 60
  const stride = eight ? 8 : 4
  const empty = eight ? 32767 : row ? 19999 : 8191
  const short = eight && test === 2
  const input = new Map()
  function add(r, i, j, ...lits) {
    if (short && r !== 64 && r >= 55) return
    const key = short ? 1 + 3200 * (r === 64 ? 55 : r) + 6 * i + j
                      : 1 + (row ? 65536 : 32768) * r + 32 * i + j
    assert(!input.has(key))
    input.set(key, new Set(lits.map(t => 2 * Math.abs(t) + Number(t < 0))))
  }
  function p(r, t) {
    if (eight && r >= 56) return 1 + 536 * 56 + 276 * (r - 56) + 110 + t
    return 1 + (eight ? 536 : row ? 1280 : 640) * r + offset + t
  }
  const gate = (r, t, d) => t % d ? empty : p(r + (d === 2 ? stride : 1), t / d)
  for (let i = 0; i <= (eight ? 6 : row ? 2 : 1); i++) {
    for (let j = 0; j <= (eight ? 6 : 2); j++) {
      const r = stride * i + j
      const lo = eight ? -205 : row ? -60 : r ? -15 : v
      const hi = eight ? 320 : row ? 1080 / (2 ** i * 3 ** j) + 60 : r ? 300 : 550
      for (let t = lo; t <= hi; t++) {
        const z = p(r, t)
        const moves = [p(r, t-u), p(r, t-v), gate(r, t, 2), gate(r, t, 3)]
        add(r, t + offset, 0, z, ...moves)
        moves.forEach((x, k) => add(r, t + offset, k + 1, -z, -x))
        if (eight && t % 5 === 0 && t + 35 <= hi) {
          add(r, t + offset, 5, ...Array.from({length: 8}, (_, k) => -p(r, t + 5*k)))
        }
      }
    }
  }
  if (eight) {
    add(64, 0, 1, -empty)
    if (test === 1) {
      add(64, 0, 0, p(0, 0))
      add(64, 0, 2, -p(0, -5))
    } else if (test === 2) {
      add(64, 0, 0, p(0, -5))
      add(64, 0, 2, -p(9, -5), -p(17, -5))
    } else {
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) {
        add(65, 8*i+j, 0, p(8*i+j, -5))
      }
      add(65, 0, 1, -p(0, 2), -p(8, 2), -p(1, 3))
      add(65, 0, 2, -p(0, 3), -p(8, 3), -p(1, 2))
    }
  } else if (row) {
    const tag = i => 19001+i
    add(16, 0, 0, -empty)
    add(16, 0, 1, ...Array.from({length: 216}, (_, i) => tag(i)))
    for (let i = 0; i < 216; i++) {
      const t = 5*i
      add(16, i, 2, -tag(i), p(0, t), gate(0, t, 2), gate(0, t, 3))
    }
    const slots = u === 1 ? [[14], [6, 11, 21]] : [[2], [3], [12, 17, 22]]
    for (let i = 0; i < 40; i++) {
      slots.forEach((s, j) => add(17, i, j, ...s.map(k => p(0, 30*i-60+k))))
    }
  } else {
    const tag = i => 8001+i
    add(12, 0, 0, -empty)
    add(12, 0, 1, ...Array.from({length: 109}, (_, i) => tag(i)))
    for (let i = 0; i <= 108; i++) {
      add(12, i, 2, -tag(i), p(0, 10+5*i))
      if (i > 0) add(12, i, 3, -tag(i), -p(0, 5+5*i))
      if (i < v) add(12, i, 4, -tag(0), -p(0, i))
    }
    const slots = u === 1 ? [6, 9] : [2, 3, 8, 12]
    for (let i = 45; i <= 360; i++) {
      if (slots.includes(i % 15)) add(13, i, 0, p(4, i-60))
    }
  }
  return input
}

// Leaf paths are little-endian binary indices. Each named page is a subtree.
function rows(src) {
  const pages = new Map()
  const tokens = src.match(/\b(?:page\d+|book) : Book :=|\.node|\.leaf|0x[0-9a-f]+|\bpage\d+/g)
  let k = 0
  function tree() {
    const token = tokens[k++]
    if (token === '.node') return [tree(), tree()]
    if (token === '.leaf') return {lits: BigInt(tokens[k++]), code: BigInt(tokens[k++])}
    assert(pages.has(token))
    return pages.get(token)
  }
  while (k < tokens.length) {
    const name = tokens[k++].split(' ')[0]
    pages.set(name, tree())
  }
  const result = []
  function visit(node, index, bit) {
    if (Array.isArray(node)) {
      visit(node[0], index, bit*2)
      visit(node[1], index+bit, bit*2)
    } else {
      assert(!result[index])
      result[index] = node
    }
  }
  visit(pages.get('book'), 0, 1)
  assert.equal(result.length, Number(src.match(/book contains (\d+) rows/)[1]))
  return result
}

function replay(family, test) {
  const name = 'Transfer14' + family + 'Book' + test
  const source = readFileSync(new URL('../IMark/Research/' + name + '.lean', import.meta.url), 'utf8')
  const input = premises(family, test)
  const short = family === 'FrontEight' && test === 2
  const bits = short ? 18n : 24n
  const mask = (1n << bits) - 1n
  const ref = short ? 176100 : 0xe00000
  const resolve = short ? 0x30000 : 0xf00000
  const proof = []
  let count = 0
  for (let {lits, code} of rows(source)) {
    const claim = new Set()
    for (let i = 0; lits; i++, lits >>= 16n) {
      assert(i < 256)
      claim.add(Number(lits & 65535n))
    }
    const stack = []
    for (let i = 0; code; i++, code >>= bits) {
      assert(i < 4096)
      const op = Number(code & mask)
      if (op < resolve) {
        const clause = op < ref ? input.get(op) : proof[op-ref]
        assert(clause, name + ' missing reference ' + op)
        stack.push(clause)
      } else {
        const pivot = op - resolve
        const a = stack.pop(), b = stack.pop()
        assert(a.has(pivot) && b.has(pivot ^ 1))
        const c = new Set(a)
        c.delete(pivot)
        for (const t of b) if (t !== (pivot ^ 1)) c.add(t)
        stack.push(c)
        count++
      }
    }
    assert.equal(stack.length, 1)
    assert.deepEqual(stack[0], claim)
    proof.push(claim)
  }
  assert.equal(proof.at(-1).size, 0)
  console.log(name, proof.length, 'rows,', count, 'resolutions, empty clause verified')
  return count
}

let total = 0
for (const test of [1, 2, 3]) total += replay('FrontEight', test)
for (const family of ['BandPump', 'BandRow']) {
  for (const game of [14, 23]) total += replay(family, game)
}
assert.equal(total, 514009)
