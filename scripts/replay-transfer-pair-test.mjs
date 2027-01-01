// Independent replay for the two positive residue tests.
// From the project root run node scripts/replay-transfer-pair-test.mjs with Node.js 22+.
// Read-only. The input paths are relative to this script. No solver or packages are needed.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

function premises() {
  const input = new Map()
  function add(r, i, j, ...lits) {
    const key = 1 + 4096*r + 8*i + j
    assert(!input.has(key))
    input.set(key, new Set(lits.map(t => 2*Math.abs(t) + Number(t < 0))))
  }
  const bit = (r, t) => 1 + 512*r + t
  const tag = q => 8200+q
  // Use the rule of ThreeBridge23.Local on its 16 rows. At a boundary
  // only moves within the rectangle supply exclusion clauses.
  for (let r = 0; r < 16; r++) {
    const a = Math.floor(r/4), b = r%4
    const size = Math.floor(504 / (2**a * 3**b)) + 24
    for (let t = 3; t < Math.min(512, size); t++) {
      const z = bit(r,t)
      const moves = [bit(r,t-2), bit(r,t-3)]
      add(r,t,1,-z,-moves[0])
      add(r,t,2,-z,-moves[1])
      if (a < 3 && t%2 === 0) {
        const half = bit(r+4,t/2)
        add(r,t,3,-z,-half)
        moves.push(half)
      }
      if (b < 3 && t%3 === 0) {
        const third = bit(r+1,t/3)
        add(r,t,4,-z,-third)
        moves.push(third)
      }
      if (a < 3 && b < 3) add(r,t,0,z,...moves)
    }
  }
  function group(d) {
    return [
      ...[1,12,31,42].map(t => bit(1,4*d+t)),
      ...[12,25,42,55,72,85].map(t => bit(4,6*d+t))
    ]
  }
  add(16,0,0,...Array.from({length:12}, (_, i) => tag(i)))
  for (let q = 0; q < 6; q++) {
    // A dry interval with a missing pair at its index scale, but
    // one of the expected losing heaps in a group is absent.
    const d = 12+3*q
    for (let i = 1; i <= 42; i++) add(17,i,q,-tag(q),-bit(0,12*i))
    for (let t = 20; t <= 24; t++) {
      if ([1,4].includes((t+30-d)%5)) add(18,q,t-20,-tag(q),-bit(9,t))
    }
    add(19,q,0,-tag(q),...group(d).map(t => -t))

    // Two groups present, yet one of the 26 samples is losing.
    const both = [...group(3*q),...group(3*q+15)]
    both.forEach((z,i) => add(20,i,q,-tag(q+6),z))
    const samples = []
    for (let t = 2; t <= 27; t++) samples.push(bit(0,12*(3*q+t)))
    add(21,q,0,-tag(q+6),...samples)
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
  const name = 'Transfer14PairTestBook'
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

assert.equal(replay(), 49747)
