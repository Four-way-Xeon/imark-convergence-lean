// Independent replay of the S23 progression 60m+41.
// From the project root run node scripts/replay-transfer-right41.mjs with Node.js 22+.
// Read-only. The input paths are relative to this script. No solver or packages are needed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

function premises() {
  const input = new Map()
  function add(row, column, part, ...lits) {
    const key = 1 + row*65536 + 8*column + part
    assert(!input.has(key))
    input.set(key, new Set(lits.map(t => Math.abs(t)*2 + Number(t<0))))
  }
  const bases = [], coefficients = []
  let offset = 1
  for (let row=0; row<32; row++) {
    const c = 3456/(2**Math.floor(row/4)*3**(row%4))
    bases.push(offset)
    coefficients.push(c)
    offset += 2*c+96
  }
  assert.equal(offset,23473)
  const bit = (r,t) => bases[r]+t
  const tag = t => 27000+t
  const mode = q => 29100+q
  for (let r=0; r<32; ++r) {
    const coeff = coefficients[r]
    const half = coeff%2 === 0, third = coeff%3 === 0
    for (let t=3; t<2*coeff+96; ++t) {
      const moves = [[1,bit(r,t-2)],[2,bit(r,t-3)]]
      if (half && t%2 === 0) moves.push([3,bit(r+4,t/2)])
      if (third && t%3 === 0) moves.push([4,bit(r+1,t/3)])
      for (const [id,dst] of moves) add(r,t,id,-bit(r,t),-dst)
      if (half && third) add(r,t,0,bit(r,t),...moves.map(v => v[1]))
    }
    if (coeff%12 === 0) {
      for (let q=0; q<5; ++q) {
        for (let t=0; t<2*coeff+96; ++t) {
          if ((coeff*q+t)%60 === 41) add(34+r,t,q,-mode(q),-bit(r,t))
        }
      }
    }
  }
  const choices = []
  for (let t=144; t<288; ++t) {
    choices.push(tag(t))
    add(33,t,0,-tag(t),mode(t%5))
    add(33,t,1,-tag(t),bit(13,t))
  }
  add(32,0,0,...choices)
  assert.equal(input.size,89410)
  return input
}

// Restore natural row indices from the alternating binary tree.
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
  const name = 'Transfer14RightFortyOneBook'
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

assert.equal(replay(),147900)
