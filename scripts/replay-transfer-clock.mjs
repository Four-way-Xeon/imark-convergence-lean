// Replay the two period-clock exclusions with Node.js 22+.
// From the project root run node scripts/replay-transfer-clock.mjs.
// Read-only. All paths are interpreted relative to this file.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const root = new URL('../IMark/Research/', import.meta.url)
const read = name => readFileSync(new URL(name + '.lean',root), 'utf8')
const sources = read('Transfer14RightClockClause')
const opening = BigInt(sources.match(/def opening : Nat := (0x[0-9a-f]+)/)[1])
const z = []
let maskBits = 0n
for (let n=0; n<4442; n++) {
  z[n] = !(z[n-2] || z[n-3] || (n%2===0 && z[n/2]) || (n%3===0 && z[n/3]))
  if (z[n]) maskBits |= 1n << BigInt(n)
}
assert.equal(maskBits,opening)

function premises(m) {
  const input = new Map()
  function add(r, i, j, ...lits) {
    const key = 1+65536*r+8*i+j
    assert(!input.has(key))
    input.set(key, new Set(lits.map(t => 2*Math.abs(t)+Number(t<0))))
  }
  const bases = [1], origin = m ? 124416 : 93312
  const rowScale = r => 2**Math.floor(r/7) * 3**(r%7)
  const width = r => Math.floor(4600/rowScale(r))+60
  const start = r => Math.floor(origin/rowScale(r))
  for (let r=0; r<63; r++) bases.push(bases[r]+width(r))
  const cells = [...sources.matchAll(/\| (?:\d+|_) => (\d+)/g)].map(e => Number(e[1]))
  assert.deepEqual(cells,bases)
  const bit = (r,t) => {
    assert(0<=r && r<63 && 0<=t && t<width(r) && Number.isInteger(t))
    return bases[r]+t
  }
  for (let r=0;r<56;r++) {
    if (r%7===6) continue
    for (let t=3;t<width(r);t++) {
      const y = start(r)+t-30
      const moves = [[1,bit(r,t-2)],[2,bit(r,t-3)]]
      for (const [d,row] of [[2,r+7],[3,r+1]]) {
        if (y%d===0) moves.push([d+1,bit(row,y/d-start(row)+30)])
      }
      add(r,t,0,bit(r,t),...moves.map(z=>z[1]))
      for (const [j,v] of moves) add(r,t,j,-bit(r,t),-v)
    }
  }
  for (let t=1221;t<=4441;t+=20) add(63,t,0,(z[t]?1:-1)*bit(0,t+30))
  assert.equal(input.size,m===0 ? 63179 : 63174)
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

function replay(m) {
  const name = 'Transfer14RightClockBook'+m
  const source = read(name)
  const input = premises(m)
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

assert.equal(replay(0),118769)
assert.equal(replay(1),106807)
