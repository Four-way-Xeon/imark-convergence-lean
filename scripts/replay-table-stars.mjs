// Reproduce the first million starting positions in Table 1, starred rows.
// No network or packages needed. Use --seeds for the latest errors and
// --patterns for the OEIS search strings (outputs only, no remote lookup).
import { deepStrictEqual, ok as assert } from 'node:assert/strict'

function truth(S, D, N) {
  const G = new Uint8Array(N)
  const cap = new Uint8Array(N)
  const input = new Uint8Array(N)
  for (let n = 0; n < N; n++) {
    let mask = 0
    for (const d of D) if (n > 0 && n % d === 0) {
      cap[n]++
      mask |= 1 << G[n/d]
    }
    input[n] = mask
    for (const s of S) if (s <= n) {
      cap[n]++
      mask |= 1 << G[n-s]
    }
    while (mask & (1 << G[n])) G[n]++
  }
  return {G,cap,input}
}

// F[a] = -1 表示此有限前缀无法确认是否已永久一致
function waits(S, D, A, N) {
  const {G,cap,input} = truth(S,D,N)
  const w = Math.max(...S), r = S.length + D.length + 1
  const M = r ** w, high = M / r
  assert(A+w < N && M <= 65536 && r <= 8)
  const digit = (z,j) => Math.floor(z/r**j) % r
  const transitions = []
  for (const d of new Set(input)) {
    const T = transitions[d] = new Uint16Array(M)
    for (let z = 0; z < M; z++) {
      let mask = d, y = 0
      for (const s of S) mask |= 1 << digit(z,w-s)
      while (mask & (1 << y)) y++
      T[z] = Math.floor(z/r) + y*high
    }
  }
  const F = new Int32Array(A+1), allowed = []
  let next = new Int32Array(M).fill(N+1)
  let row = new Int32Array(M), target = 0
  for (let j = 1; j <= w; j++) target = target*r + G[N-j]
  next[target] = 0
  for (let n = N-1; n >= w; n--) {
    const T = transitions[input[n]], lo = G[n]*high, hi = lo+high
    for (let z = 0; z < M; z++) {
      const y = T[z]
      row[z] = next[y] || ((y < lo || y >= hi) ? n+1 : 0)
    }
    const a = n-w
    if (a <= A) {
      let key = 0
      for (let j = 0; j < w; j++) key = key*r + cap[a+j]
      if (!allowed[key]) {
        const list = []
        for (let z = 0; z < M; z++) {
          let legal = true
          for (let j = 0; j < w; j++) if (digit(z,j) > cap[a+j]) legal = false
          if (legal) list.push(z)
        }
        allowed[key] = Uint16Array.from(list)
      }
      const seeds = allowed[key]
      let end = a+w
      for (let i = 0; i < seeds.length; i++) end = Math.max(end,row[seeds[i]])
      F[a] = end === N+1 ? -1 : end-a
    }
    const tmp = next
    next = row
    row = tmp
  }
  return F
}

// 另一种从真值开始的正向逐条复核，独立于上面的历史编码
function replay(u,w,a,c) {
  const moves = n => [
    ...[u,w].filter(s => n >= s).map(s => n-s),
    ...[2,3].filter(d => n > 0 && n%d === 0).map(d => n/d)]
  const mex = arr => { let k = 0; while (arr.includes(k)) k++; return k }
  const G = []
  for (let m = 0; m < a+c+2*w; m++) G.push(mex(moves(m).map(t => G[t])))
  let seeds = [[]]
  const caps = Array.from({length:w},(_,i) => moves(a+i).length)
  for (const d of caps)
    seeds = seeds.flatMap(prev => Array.from({length:d+1},(_,v) => prev.concat(v)))
  let full = w, bit = w, histogram = {}, zeroSeed
  const latest = []
  for (const seed of seeds) {
    const f = [...seed]
    for (let j = w; j < c+2*w; j++) {
      const m = a+j
      const div = [2,3].filter(d => m%d === 0).map(d => G[m/d])
      const v = mex([f[j-u],f[j-w],...div])
      f.push(v)
      if (v !== G[m]) full = Math.max(full,j+1)
      if ((v===0) !== (G[m]===0)) bit = Math.max(bit,j+1)
    }
    const x = f[c-1]
    if (x !== G[a+c-1]) latest.push(seed.join(''))
    for (let j = c; j < c+w; j++) assert(f[j] === G[a+j])
    histogram[x] = (histogram[x] || 0)+1
    if (!seed.some(Boolean)) zeroSeed = f.slice(c-1,c+w)
  }
  assert(full===c && latest.length > 0)
  if (process.argv.includes('--seeds')) console.log({a,latest})
  return {caps,total:seeds.length,full,bit,histogram,zeroSeed,
    trueSeed:G.slice(a,a+w),actual:G.slice(a+c-1,a+c+w)}
}

for (const [u,w] of [[1,4],[2,3]]) {
  const F = waits([u,w],[2,3],1000000,1012000)
  let max = 0, starts = []
  for (let a = 0; a < 1000000; a++) {
    assert(F[a]>=w && F[a]<=1+F[a+1])
    if (F[a] > max) { max = F[a]; starts = [] }
    if (F[a] === max) starts.push(a)
  }
  const reference = u === 1 ? [6551,343182,660,6545,240,180,60] :
    [5816,639200,23,5802,64,16,48]
  const [c,a,atMillion,bit,total,twos,threes] = reference
  deepStrictEqual([max,starts,F[1000000]],[c,[a],atMillion])
  const direct = replay(u,w,a,c)
  deepStrictEqual([direct.bit,direct.total,direct.histogram],
    [bit,total,{2:twos,3:threes}])
  console.log({u,w,max,starts,atMillion,direct})
}

if (process.argv.includes('--patterns')) {
  const patterns = new Map()
  function add(name,a,n=20) {
    if (a.length<n || new Set(a.slice(0,n)).size<2) return
    const key = a.slice(0,n).join(",")
    if (!patterns.has(key)) patterns.set(key,[])
    patterns.get(key).push(name)
  }
  const games = [
    [[1,4],[2,3],"S14"], [[2,3],[2,3],"S23"],
    [[1,4],[6],"S14d6"], [[2,3],[6],"S23d6"],
    [[1,4],[11],"S14d11"], [[2,3],[11],"S23d11"],
    [[1,2],[4],"S12d4"], [[1,2],[5],"S12d5"],
    [[1,2,3],[5],"S123d5"], [[1],[2],"S1d2"],
    [[1],[3],"S1d3"], [[1],[5],"S1d5"],
    [[3,15],[2,3],"S3,15"], [[3,195],[2,3],"S3,195"],
    [[9,585],[2,3],"S9,585"], [[9,45],[2,3],"S9,45"]]
  for (const [S,D,name] of games) {
    const N=32768, G=Array.from(truth(S,D,N).G), Z=G.map(x => +(x===0))
    const positions = v => v.flatMap((z,i) => z?[i]:[])
    add(name+"G",G)
    add(name+"P",positions(Z))
    add(name+"Z",Z,40)
    if (["S14","S23"].includes(name)) {
      const sig=Z.filter((z,i) => i%6===5)
      add(name+"Z6",sig,40)
      add(name+"P6",positions(sig))
      const runs=[]
      for (let i=0; i<sig.length;) {
        let j=i
        while (j<sig.length && sig[j]===sig[i]) j++
        runs.push([i,sig[i],j-i])
        i=j
      }
      for (const z of [0,1]) {
        const rr=runs.filter(x => x[1]===z)
        add(name+"run"+z,rr.map(x=>x[2]),28)
        add(name+"start"+z,rr.map(x=>x[0]))
        for (const k of [2,3,4,5])
          add(name+"st"+z+"_"+k,rr.filter(x => x[2]>=k).map(x=>x[0]),16)
      }
    }
    if (Math.max(...S)<=4) {
      const F=Array.from(waits(S,D,255,N))
      const stop=F.indexOf(-1)
      add(name+"F",F.slice(0,stop<0?F.length:stop))
    }
  }
  assert(patterns.size===75)
  console.log(Object.fromEntries(patterns))
}

// Independent check of the four interval tables, including reversed
// lower digits at intermediate stages in all four bases.
function testProduct() {
  let seed=930227
  const rnd = n => {
    seed=(Math.imul(seed,1664525)+1013904223)>>>0
    return (seed>>>8)%n
  }
  let total=0, reverse=0, eq=0, valid=0
  for (const b of [2,3,5,7]) {
    const Q=5, N=4, I=Array.from({length:Q},(_,i)=>i)
    const states=Array.from({length:N},(_,i)=>i)
    const delta=states.map(()=>Array.from({length:b},()=>rnd(N)))
    const out=states.map(()=>I.map(()=>rnd(Q)))
    delta[0][0]=0
    const mul=(A,B)=>A.map(i=>B[i])
    const prod=L=>L.reduce((x,y)=>mul(x,y),I)
    const digit=m=>m.toString(b).split("").reduce((s,d)=>delta[s][+d],0)
    const action=Array.from({length:120},(_,i)=>out[digit(i)])
    function check(l,h) {
      let x=l,y=h,j=0,flag=0,at=out,pt=states.map(()=>I),ut=out,jt=pt
      let lowerGreater=false
      while (x>0 || y>0 || j<2) {
        const L=x%b,H=y%b
        x=(x-L)/b
        y=(y-H)/b
        j++
        if (L!==H) flag=Math.sign(L-H)
        if (flag>0 && l<h) lowerGreater=true
        const At=[],Pt=[],Ut=[],Jt=[]
        for (let s=0;s<N;s++) {
          const ds=delta[s],a=ds.map(e=>at[e]),p=ds[H],u=ds[L]
          At.push(prod(a))
          Pt.push(prod([...a.slice(0,H),pt[p]]))
          Ut.push(prod([ut[u],...a.slice(L+1)]))
          Jt.push(L<H ? prod([ut[u],...a.slice(L+1,H),pt[p]]) :
            (L===H ? jt[u] : I))
        }
        at=At
        pt=Pt
        ut=Ut
        jt=Jt
      }
      if (flag!==Math.sign(l-h)) throw Error("flag")
      if (l<=h) {
        const direct=prod(action.slice(l,h))
        if (jt[0].some((v,i)=>v!==direct[i])) throw Error("product")
        valid++
        if (l===h) eq++
        if (lowerGreater) reverse++
      }
      total++
    }
    for (let i=0;i<=100;i++) for (let j=0;j<=100;j++) check(i,j)
  }
  return {total,valid,eq,reverse}
}
console.log(testProduct())
