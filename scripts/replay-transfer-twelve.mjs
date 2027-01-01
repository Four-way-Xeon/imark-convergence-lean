// Replay the twelve-step resolution certificate.
// From the project root run node scripts/replay-transfer-twelve.mjs with Node.js 22+.
// Read-only. The input paths are relative to this script. No solver or packages are needed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

// Column 504 is the zero offset in every row. Row 4a+b is centred at
// 216h/(2^a*3^b). We use only the displayed ranges of each row.
function premises() {
  const input = new Map()
  function add(r, i, j, ...lits) {
    const key = 1 + 32768 * r + 32 * i + j
    assert(!input.has(key))
    input.set(key, new Set(lits.map(t => 2 * Math.abs(t) + Number(t < 0))))
  }
  const bit = (r, t) => 1 + 1024*r + 504+t
  const tag = i => 16001+i
  const blocked = 16383
  for (let a = 0; a < 3; a++) {
    for (let b = 0; b <= 3; b++) {
      const r = 4*a+b
      const scale = 2**a * 3**b
      const size = Math.floor(480 / scale) + 6
      for (let t = -size; t <= size; t++) {
        assert(2160/scale + t >= 3)
        const z = bit(r, t)
        add(r, 504+t, 1, -z, -bit(r, t-2))
        add(r, 504+t, 2, -z, -bit(r, t-3))
        if (b === 3) continue
        const half = t % 2 ? blocked : bit(r+4, t/2)
        const third = t % 3 ? blocked : bit(r+1, t/3)
        add(r, 504+t, 0, z, bit(r, t-2), bit(r, t-3), half, third)
        add(r, 504+t, 3, -z, -half)
        add(r, 504+t, 4, -z, -third)
      }
    }
  }
  add(16, 0, 0, -blocked)
  add(16, 0, 1, ...Array.from({length: 6}, (_, k) => tag(k)))
  for (let i = -40; i <= 40; i++) add(16, 504+12*i, 2, -bit(0, 12*i))

  // At index scale test the blocks [-18,-1] and [0,17]. Tag zero
  // requires all five pairs on the left. Tag q+1 forbids pair q on
  // the left and requires it on the right.
  for (let q = 0; q < 5; q++) {
    const left = [], right = []
    for (let t = -18; t < 18; t++) {
      if (![1,4].includes((504+t-q) % 5)) continue
      if (t < 0) {
        left.push(bit(9,t))
        add(17, q, 20+t, -tag(q+1), -bit(9,t))
      } else right.push(bit(9,t))
    }
    add(17, q, 0, -tag(0), ...left)
    add(17, q, 1, -tag(q+1), ...right)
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

function replay() {
  const name = 'Transfer14TwelveBook'
  const source = readFileSync(new URL('../IMark/Research/' + name + '.lean', import.meta.url), 'utf8')
  const input = premises()
  const bits = 24n
  const mask = (1n << bits) - 1n
  const ref = 0xe00000
  const resolve = 0xf00000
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

assert.equal(replay(), 44579)
