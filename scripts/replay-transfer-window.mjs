// Independent replay of the step-sixty tests with a single losing centre.
// From the project root run node scripts/replay-transfer-window.mjs with Node.js 22+.
// Read-only. The input paths are relative to this script. No solver or packages are needed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

function premises(u, deep) {
  const v = 5-u
  const input = new Map()
  const rowStride = deep ? 65536 : 4096
  function add(r, i, j, ...lits) {
    const key = 1 + rowStride*r + 8*i + j
    assert(!input.has(key))
    input.set(key, new Set(lits.map(t => 2*Math.abs(t) + Number(t < 0))))
  }
  const stride = deep ? 6 : 4
  const rows = deep ? 30 : 16
  const origin = deep ? 3888 : 216
  const width = deep ? 8050 : 504
  let offset = 1
  const bases = [], sizes = [], coefficients = []
  for (let r = 0; r < rows; r++) {
    const a = Math.floor(r/stride), b = r%stride
    const d = 2**a * 3**b
    const size = Math.min(deep ? 8192 : 512, Math.floor(width/d)+24)
    coefficients.push(origin / d)
    sizes.push(size)
    bases.push(offset)
    offset += deep ? size : 512
  }
  if (deep) assert.equal(offset, 24072)
  function bit(r,t) {
    assert(r >= 0 && r < rows && t >= 0 && t < sizes[r])
    return bases[r]+t
  }
  for (let r = 0; r < rows; r++) {
    const haveHalf = r+stride < rows, haveThird = r%stride < stride-1
    for (let t = v; t < sizes[r]; t++) {
      const z = bit(r,t)
      const moves = [bit(r,t-u), bit(r,t-v)]
      add(r,t,1,-z,-moves[0])
      add(r,t,2,-z,-moves[1])
      if (haveHalf && t%2 === 0) {
        const half = bit(r+stride,t/2)
        add(r,t,3,-z,-half)
        moves.push(half)
      }
      if (haveThird && t%3 === 0) {
        const third = bit(r+1,t/3)
        add(r,t,4,-z,-third)
        moves.push(third)
      }
      if (haveHalf && haveThird) add(r,t,0,z,...moves)
    }
  }
  const tag = t => deep ? 27000+t-1296 : 8200+t
  const mode = q => (deep ? 29100 : 8700)+q
  const tags = []
  for (let t = deep ? 1296 : 24; t < (deep ? 3240 : 360); t++) {
    let r = 6
    if (deep) {
      if (![65,70,97].includes(t%108)) continue
    } else {
      const extra = (u === 1 ? [3,5,10,21,31,33] : [25,29,34]).includes(t%36)
      if (!extra && t < 60) r = 5
      else if (extra && u === 1 && t >= 144) r = 0
      else if (extra && u === 2 && t >= 72 && t < 180 && ![65,70,97].includes(t%108)) r = 4
      else continue
    }
    tags.push(tag(t))
    const b = [0,1,2,3,4].find(q => (coefficients[r]*q+t)%5 === 0)
    assert(b !== undefined)
    add(deep ? 32 : 17, t, 0, -tag(t), mode(b))
    add(deep ? 32 : 17, t, 1, -tag(t), bit(r,t))
  }
  add(deep ? 30 : 16, 0, 0, ...tags)
  for (let r = 0; r < rows; r++) {
    if (coefficients[r]%12) continue
    for (let t = 0; t < sizes[r]; t++) {
      for (let q = 0; q < 5; q++) {
        if ((coefficients[r]*q+t)%60 === 24*u) add((deep ? 33 : 18)+r, t, q, -mode(q), bit(r,t))
      }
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

function replay(u, deep = false) {
  const name = deep ? 'Transfer14Single60DeepBook' : 'Transfer14Single60LightBook'+u+(5-u)
  const source = readFileSync(new URL('../IMark/Research/' + name + '.lean', import.meta.url), 'utf8')
  const input = premises(u,deep)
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

assert.equal(replay(1), 19809)
assert.equal(replay(2), 10183)
assert.equal(replay(2,true), 50785)
