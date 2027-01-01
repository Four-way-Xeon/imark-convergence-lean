// Prefix witnesses for IMark/Research/OddExamples.lean and OddThreeSeven.lean.
// A set bit i denotes a zero game value at heap i.
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'

const src = process.argv[2] && readFileSync(process.argv[2], 'utf8')
const cases = [[1,5,18],[7,23,52],[11,15,142],[1,9,332],[9,17,108],[9,25,92],
  [1,3,2],[7,51,412],[33,49,880]]
function bits(u, v, n) {
  let x = 1n
  const zero = k => (x >> BigInt(k)) & 1n
  for (let j = 1; j < n; ++j) {
    if (j >= u && zero(j-u) || j >= v && zero(j-v) ||
        j % 2 === 0 && zero(j / 2) || j % 3 === 0 && zero(j / 3)) continue
    x |= 1n << BigInt(j)
  }
  return x
}
for (const [u,v,m] of cases) {
  const x = bits(u,v,m+1+2*v)
  assert.ok((x >> BigInt(m)) & 1n)
  for (let j = m+2; j < m+1+2*v; j += 2) assert.equal((x >> BigInt(j)) & 1n, 0n)
  const word = '0x' + x.toString(16)
  console.log(u,v,m,word)
  if (src !== undefined) assert.ok(src.includes(word))
}
console.log(3,7,'first 24','0x' + bits(3,7,24).toString(16))
