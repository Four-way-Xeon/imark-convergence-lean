// Independent replay for the first game's coverage criterion.
// Node.js 22+, read-only, using no solver or external packages.
// The tree reader follows replay-transfer-books.mjs in this repository.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

function premises() {
  const clauses = new Map()
  function add(r, i, j, ...literals) {
    const address = 1 + (r * 256 + i) * 256 + j
    assert(!clauses.has(address))
    clauses.set(address, new Set(literals.map(n => 2 * Math.abs(n) + Number(n < 0))))
  }
  const bit = (bank, r, t) => 1 + (9 * bank + r) * 128 + t
  const z = (r, t) => bit(0, r, t)
  const gate = (r, t, d) => bit(d-1, r, t)
  const residue = (r, d, e) => bit(3, r, e + (d === 2 ? 0 : 2))
  const single = (r, t) => bit(4, r, t)
  const twice = (r, j) => bit(5, r, j)
  const range = n => Array.from({length: n}, (_, i) => i)
  for (const r of range(9)) {
    // The actual game on the row's heap at offset i-60 from its centre.
    for (const i of range(120)) {
      const followers = [z(r, i), z(r, i+3), gate(r, i, 2), gate(r, i, 3)]
      const target = z(r, i+4)
      add(r, i, 0, target, ...followers)
      followers.forEach((x, j) => add(r, i, j+1, -target, -x))
      for (const d of [2, 3]) {
        const parent = d === 2 ? r-3 : r-1
        const live = d === 2 ? r >= 3 : r%3 !== 0
        const offset = 64 + (i-60+5*(i%d))/d
        const child = z(parent, offset)
        const valid = residue(r, d, i%d)
        const hit = gate(r, i, d)
        const slot = d === 2 ? 5 : 8
        add(r, i, slot, -hit, valid)
        if (live) {
          add(r, i, slot+1, -hit, child)
          add(r, i, slot+2, hit, -valid, -child)
        }
        add(r, i, 9+d, -single(r, i), valid)
      }
      add(r, i, 13, -single(r, i), ...followers)
      for (const a of range(4)) for (const b of range(a)) {
        add(r, i, 14+4*b+a, -single(r, i), -followers[b], -followers[a])
      }
    }
    // Residues modulo 2 and 3 and the consistency of the quotient rows.
    for (const d of [2, 3]) {
      const choices = range(d).map(e => residue(r, d, e))
      add(9, r, d, ...choices)
      for (const a of range(d)) for (const b of range(a)) {
        add(9, r, 4+9*d+3*a+b, -choices[a], -choices[b])
      }
    }
    for (const s of range(6)) {
      if (r >= 3) add(9, r, 50+s, -residue(r, 2, s%2),
        -residue(r-3, 3, Math.floor(s/2)), residue(r, 3, s%3))
      if (r%3) add(9, r, 60+s, -residue(r, 3, s%3),
        -residue(r-1, 2, Math.floor(s/3)), residue(r, 2, s%2))
    }
    // At least two of seven indicators must hold. Omit each one in turn.
    for (const b of range(22)) {
      const block = range(5).map(j => z(r, 13+5*b+j))
      block.push(single(r, 3+5*b), twice(r, b))
      for (const j of range(7)) add(11+r, b, j, ...block.filter((_, k) => j !== k))
      add(11+r, b, 7, -twice(r, b), residue(r, 3, (22-b)%3))
      if (r < 6) for (const e of range(2)) {
        const i = 10*b-52-5*e
        if (i >= 0 && i < 120) {
          add(11+r, b, 8+e, -twice(r, b), -residue(r+3, 2, e), single(r+3, i))
        }
      }
    }
  }
  add(10, 0, 0, z(5, 64))
  add(10, 0, 1, -z(5, 59))
  add(10, 0, 2, residue(8, 2, 0))
  assert.equal(clauses.size, 22017)
  return clauses
}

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
  const name = 'RayPaidBook'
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

assert.equal(replay(), 16708)
