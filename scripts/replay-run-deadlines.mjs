// Independent replay of sharpness and of the four-query lower bound.
// Uses only the rules and the witness positions. No Lean files or solver.
import assert from 'node:assert/strict'

function outcomes(u) {
  const v = 5 - u, states = 1 << v
  const move = (s, blocked) => {
    const z = Number(!blocked && !(s & (1 << (u-1))) && !(s & (1 << (v-1))))
    return ((s << 1) | z) & (states-1)
  }
  const first = new Uint8Array(65536)
  first[0] = 1
  for (let n = 1; n < first.length; n++) {
    first[n] = Number(!((n >= u && first[n-u]) || (n >= v && first[n-v]) ||
        (n % 2 === 0 && first[n/2]) || (n % 3 === 0 && first[n/3])))
  }
  const windows = new Map()
  const half = n => Math.floor(n/2), third = n => Math.floor(n/3)

  // Return an exact reader on [lo, hi]. At a large heap we know the
  // division inputs recursively, then let every possible incoming state
  // traverse a longer interval. Agreement eliminates the unknown past.
  function read(lo, hi) {
    assert(Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && 0 <= lo && lo <= hi)
    if (hi < first.length) return n => first[n]
    const cached = windows.get(hi)
    if (cached && cached.lo <= lo) return cached.get
    for (let width = 128; ; width *= 2) {
      const start = Math.max(0, lo - width)
      const a = read(half(start), half(hi))
      const b = read(third(start), third(hi))
      const gate = n => (n % 2 === 0 && a(n/2)) || (n % 3 === 0 && b(n/3))
      let s
      if (start === 0) {
        // The exact opening uses zero for nonexistent predecessors.
        s = 0
      } else {
        const possible = Array.from({length: states}, (_, j) => j)
        let size = states
        for (let n = start; n < lo && size > 0; ++n) {
          const blocked = gate(n)
          let used = 0, next = 0
          for (let j = 0; j < size; ++j) {
            const x = move(possible[j], blocked)
            if (!(used & (1 << x))) {
              used |= 1 << x
              possible[next++] = x
            }
          }
          size = next
        }
        if (size !== 1) continue
        s = possible[0]
      }
      const bits = new Uint8Array(hi - lo + 1)
      for (let n = start === 0 ? 0 : lo; n <= hi; ++n) {
        s = move(s, n !== 0 && gate(n))
        if (n >= lo) bits[n-lo] = s & 1
      }
      const get = n => {
        assert(lo <= n && n <= hi)
        return bits[n-lo]
      }
      windows.set(hi, {lo, get})
      return get
    }
  }
  return read
}

// Within a seed, the least significant bit is the earliest position.
function play(read,u,a,len) {
  const v=5-u
  const p=read(Math.floor(a/2),Math.floor((a+len-1)/2))
  const q=read(Math.floor(a/3),Math.floor((a+len-1)/3))
  const rows=[]
  for(let seed=0;seed<1<<v;seed++) {
    const z=Array.from({length:v},(_,i)=>(seed>>i)&1)
    for(let i=v;i<len;i++) {
      const m=a+i
      const gate=(m%2===0 && p(m/2)) || (m%3===0 && q(m/3))
      z.push(Number(!(gate || z[i-v] || z[i-u])))
    }
    rows.push(z)
  }
  let last=len-1
  while(rows.every(z=>z[last]===rows[0][last])) --last
  return {last,rows}
}

const read14=outcomes(1), read23=outcomes(2)
// u, loss, length, sample index, proposed sharp binary offset
const data=[
  [1, 0, 6, 9792189, 91],
  [1, 0, 7, 9792189, 91],
  [1, 0, 8, 2105085, 41],
  [1, 0, 9, 2105085, 41],
  [2, 0, 5, 315248, 20],
  [2, 0, 6, 81383, 13],
  [2, 1, 5, 26891, 21],
  [2, 1, 6, 29777, 18],
  [2, 1, 7, 87146276884, 12]
]
for (const [u,loss,k,n,c] of data) {
  const read=u===1?read14:read23
  const v=5-u,T=6*n+5
  const real=read(T,T+6*(k-1))
  for(let i=0;i<k;i++) assert.equal(real(T+6*i),loss)
  const {last,rows}=play(read,u,T-v,c+v)
  assert.equal(last,c-1)
  assert.notEqual(rows[1<<(v-1)][last],rows[1<<(v-2)][last])
}
console.log('All nine lower bounds and the full agreement window at each witness agree.')

function incoming(n) {
  assert.equal(n%432,340)
  const block=(x,len)=>{
    const get=read23(x,x+len-1)
    return Array.from({length:len},(_,i)=>get(x+i))
  }
  return [...block(3*n-27,51),...block(2*n-18,34)]
}
function seven(n) {
  const T=6*n+5,get=read23(T,T+36)
  return Array.from({length:7},(_,j)=>get(T+6*j)).every(Boolean)
}
const yes=87146276884
assert(seven(yes))
const word=incoming(yes)
assert.equal(word.join(''),'0110000010001100001100011000110000110000110001100010110000110001100011000010001000100')
const no=[
  7824724, 11116996, 9941092, 1475188, 527403220, 3267556, 12844996, 24533188, 5241364, 6326116, 221956, 4810660, 550276
]
const witnesses=no.map(n=>{
  assert(!seven(n))
  return incoming(n)
})
const four=[69,82,19,41]
assert(four.every(i=>word[i]))
assert(witnesses.every(bits=>!four.every(i=>bits[i])))
let count=0
for(let a=0;a<85;a++)for(let b=a+1;b<85;b++)for(let c=b+1;c<85;c++) {
  assert(witnesses.some(w=>w[a]===word[a] && w[b]===word[b] && w[c]===word[c]))
  ++count
}
assert.equal(count,98770)
console.log('All',count,'triples are matched by negative instances.')

const A=6*(yes-9)
for(let i=-1;i<=78;i++) {
  const end=i===-1?2:i<=65?68:i===66?79:i<=77?80:89
  const {last,rows}=play(read23,2,A+i,102-i)
  assert.equal(i+last+1,end)
  if ([0,66,67,78].includes(i)) {
    for(const row of rows)assert.equal(row[last],row[2]^Number(i===78))
  }
}
console.log('The 80 starting windows have exactly the five predicted absolute deadlines.')
