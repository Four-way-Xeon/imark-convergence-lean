// Node.js, no packages. Run without arguments to recompute the two games.
// With arguments d a, print the two exact waits at a using BigInts.
import { deepStrictEqual, equal, ok } from 'node:assert/strict'

function deadline(u, d, a) {
  if (d < 2n || d % 5n !== 1n || a < 0n) throw Error('Need d > 1, d mod 5 = 1, a >= 0')
  const j = u === 1 ? 1n : 3n
  let previous, before
  for (let R = d*d; ; R *= d) {
    for (const c of u === 1 ? [2n, 5n] : [1n, 3n, 5n, 7n]) {
      const marker = (((d-1n)*c + j)*R - j*d)/(d-1n)
      if (u === 1) {
        if (a + 6n*d + 6n <= marker)
          return previous !== undefined && a + 5n*d + 4n <= previous ?
            marker - 2n : marker + 1n
      } else {
        if (before) return marker + 1n
        const coefficient = c % 4n === 1n ? 8n : 11n
        before = a + coefficient*d + 3n <= marker
      }
      previous = marker
    }
  }
}

function mex(mask) {
  let k = 0
  while (mask & (1 << k)) k++
  return k
}

// Independent recurrence. The possible histories are base-4 numbers
// whose oldest digit is most significant. For each state and each start,
// compute the first time the predicted window equals the true one.
// Infinity marks insufficient horizon, even for a single legal seed.
function verify(u, d, limit) {
  const v = 5-u, count = 4**v, high = count/4
  const want = a => Number(deadline(u, BigInt(d), BigInt(a))) - a
  const H = limit + want(limit) + 5
  const truth = new Uint8Array(H+v), degree = new Uint8Array(H+v)
  for (let n = 1; n < truth.length; n++) {
    let mask = 0
    for (const s of [u,v]) if (n >= s) {
      mask |= 1 << truth[n-s]
      degree[n]++
    }
    if (n % d === 0) {
      mask |= 1 << truth[n/d]
      degree[n]++
    }
    truth[n] = mex(mask)
  }
  const move = Array.from({length:5}, (_,i) => Uint8Array.from({length:count}, (_,s) => {
    const mask = (1 << (s >> (2*(v-1)))) | (1 << ((s >> (2*(u-1))) & 3))
    return (s%high)*4 + mex(i===4 ? mask : mask|(1<<i))
  }))
  function frame(a) {
    let s = 0
    for (let j=0; j<v; j++) s = s*4 + truth[a+j]
    return s
  }
  const cache = new Map()
  function legal(a) {
    let code = 0
    for (let i=0; i<v; i++) code = code*4 + degree[a+i]
    if (!cache.has(code)) {
      let seeds = [0]
      for (let i=0; i<v; i++)
        seeds = seeds.flatMap(s => Array.from({length:degree[a+i]+1}, (_,j) => s*4+j))
      cache.set(code, seeds)
    }
    return cache.get(code)
  }

  let next = new Float64Array(count).fill(Infinity), row = new Float64Array(count)
  next[frame(H)] = 0
  let top = -Infinity, bottom = -Infinity, eventual = -Infinity
  const exceptions = []
  for (let a=H-1; a>=0; a--) {
    const m = a+v
    const tr = move[m%d===0 ? truth[m/d] : 4]
    for (let s=0; s<count; s++) row[s] = 1+next[tr[s]]
    row[frame(a)] = 0
    if (a<=limit) {
      let f = v
      for (const seed of legal(a)) f = Math.max(f, row[seed])
      ok(Number.isFinite(f), 'Horizon insufficient at ' + [u,d,a])
      equal(f, want(a), 'Deadline mismatch at ' + [u,d,a])
      if (u===1) {
        const p=(d-1)*(2*d-4), q=5*d-4, e=2*d-4, score=q*f-p*a
        if (score>e-p-q && score<e) exceptions.push([a,score])
        top = Math.max(top,score)
        bottom = Math.max(bottom,-f)
      } else if (d===6) {
        top = Math.max(top,2*f-5*a)
        const score = 5*a-19*f
        if (score > -1693) exceptions.push(a)
        bottom = Math.max(bottom,score)
        if (a>=148) eventual = Math.max(eventual,score)
      } else {
        top = Math.max(top,(7*d-4)*f-(d-1)*(3*d-4)*a)
        bottom = Math.max(bottom,2*(d-1)*a-(5*d-2)*f)
      }
    }
    const tmp=next
    next=row
    row=tmp
  }
  if (u===1) {
    equal(top,12*d**3+6*d*d-19*d+8)
    equal(bottom,-6*d-7)
    deepStrictEqual(exceptions.reverse(), d===6 ? [[74,-22],[443,-40]] : [])
  } else if (d===6) {
    deepStrictEqual([top,bottom,eventual],[370,-1621,-1693])
    deepStrictEqual(exceptions.reverse(),[145,146,147])
  } else {
    equal(top,33*d**3+15*d*d-5*d-4)
    equal(bottom,14-56*d*d)
  }
  return {subtractions:[u,v].join(','), divisor:d, starts:limit+1, top, bottom}
}

if (process.argv.length===2) {
  const stats = []
  for (const u of [1,2])
    for (let d=6; d<=51; d+=5) stats.push(verify(u,d,20000))
  console.table(stats)
  console.log(stats.reduce((s,x) => s+x.starts,0), 'legal-start comparisons passed.')
} else {
  if (process.argv.length!==4) throw Error('Usage: node scripts/replay-fifth-stairs.mjs [d a]')
  const [d,a] = process.argv.slice(2).map(BigInt)
  for (const u of [1,2]) {
    const y = deadline(u,d,a)
    console.log('Subtract',u,'or',5-u,'  wait',String(y-a),'  deadline',String(y))
  }
}
