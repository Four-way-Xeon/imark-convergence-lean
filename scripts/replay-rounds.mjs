// Independent replay of Rounds.lean. Compute every outcome from heap zero.
// One byte per heap, so the largest replay uses about 188 MiB.
import assert from 'node:assert/strict'

const examples = [
  ['first',1,1719519,1725916,[
    [2,1722043,1722313,[1722045,1722211,1722052,1722313,1722204]],
    [2,1720739,1721599,[1720770,1720741,1720777,1720753,1721599]],
    [2,1721600,1724696,[1721755,1722211,1721607,1722313,1721779]]
  ]],
  ['second',2,146987072,146988504,[
    [1,146987372,146988204,[146988140,146987786,146987377,146987513,146988204]]
  ]],
  ['single',2,196857460,196860100,[
    [0,196857717,196858403,[196857720,196857721,196858097,196858403,196858369]],
    [0,196858404,196858727,[196858410,196858421,196858727,196858583,196858404]],
    [0,196858728,196859843,[196858740,196858731,196858732,196859843,196858909]]
  ]]
]

function compute(u, limit) {
  const z = new Uint8Array(limit + 1)
  z[0] = 1
  for (let n = 1; n <= limit; n++) {
    const gate = (n % 2 === 0 && z[n/2]) || (n % 3 === 0 && z[n/3])
    z[n] = Number(!(gate || (n >= u && z[n-u]) || (n >= 5-u && z[n-5+u])))
  }
  return z
}

for (const u of [1,2]) {
  const cases = examples.filter(e => e[1] === u)
  const v = 5-u
  const z = compute(u, Math.max(...cases.map(e => e[3])))
  for (const [name,,a,b,rounds] of cases) {
    assert.equal(z[b], 1)
    let wrong = 0
    for (let seed = 0; seed < 1<<v; seed++) {
      // A one denotes a zero score. The all-ones mask guesses all scores zero.
      const y = new Uint8Array(b-a+1)
      for (let j = 0; j < v; j++) y[j] = seed >> j & 1
      for (let j = v; j < y.length; j++) {
        const n = a+j
        const gate = (n % 2 === 0 && z[n/2]) || (n % 3 === 0 && z[n/3])
        y[j] = Number(!(gate || y[j-u] || y[j-v]))
      }
      if (y[b-a] !== z[b]) wrong++
      if (seed === (1<<v)-1) assert.equal(y[b-a],0)
    }
    assert.equal(wrong,1<<(v-1))
    for (const [d,left,right,heaps] of rounds) {
      assert.ok(a <= left && left <= right && right < b)
      assert.equal(heaps.length,5)
      for (const [r,m] of heaps.entries()) {
        assert.ok(left <= m-d && m <= right)
        assert.equal(m%5,r)
        assert.equal(z[m-d],1)
        assert.equal(z[m],1)
      }
      console.log(name, { a, b, wrong, masks: 1<<v, d, left, right })
    }
  }
}
