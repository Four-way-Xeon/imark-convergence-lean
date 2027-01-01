// Node.js 22+. Independent numerical checks for the large anchors.
// No Lean files, certificates or saved values are read. Numbers outside
// the safe integer range are always BigInts. Run from the repository root.
import assert from 'node:assert/strict'

function game(u) {
  const v = 5-u, size = 5**v
  function mex(mask) {
    let g = 0
    while (mask & (1 << g)) ++g
    return g
  }
  // A memory stores the v previous values as base-five digits, newest last.
  // Each mask lists the values met by legal division moves.
  const step = Array.from({length:32}, (_, mask) =>
    Uint16Array.from({length:size}, (_, s) => {
      const a = Math.floor(s / 5**(u-1)) % 5
      const b = Math.floor(s / 5**(v-1))
      const z = mex(mask | (1 << a) | (1 << b))
      // Masks with more than two bits cannot arise.
      return (5*s) % size + z
    }))
  const memory = new Uint16Array(size), fresh = new Uint16Array(size)
  const seen = new Uint8Array(size)
  // Digit bounds for the actual initial positions with both subtractions legal.
  const seeds = Array.from({length:6}, (_, residue) => {
    const out = []
    nextSeed: for (let s=0; s<size; ++s) {
      let t = s
      for (let j=v-1; j>=0; --j) {
        const k = residue+j
        const moves = 2 + Number(k%2===0) + Number(k%3===0)
        if (t%5 > moves) continue nextSeed
        t = Math.floor(t/5)
      }
      out.push(s)
    }
    return Uint16Array.from(out)
  })
  // The true game from heap zero. Only positive heaps admit division.
  const base = new Uint8Array(100000)
  for (let i=1; i<base.length; ++i) {
    let mask = 0
    if (i>=u) mask |= 1 << base[i-u]
    if (i>=v) mask |= 1 << base[i-v]
    if (i%2===0) mask |= 1 << base[i/2]
    if (i%3===0) mask |= 1 << base[i/3]
    base[i] = mex(mask)
  }
  const small = {at:0n, values:base}
  const cache = new Map()

  function gate(lo, hi) {
    const a = exact(lo/2n,hi/2n), b = exact(lo/3n,hi/3n)
    const i2 = Number(lo/2n-a.at), i3 = Number(lo/3n-b.at)
    const k2 = Number(lo%2n), k3 = Number(lo%3n)
    const n = Number(hi-lo+1n)
    assert(Number.isSafeInteger(n) && n>0)
    assert(i2>=0 && i2+Math.floor((n-1+k2)/2)<a.values.length)
    assert(i3>=0 && i3+Math.floor((n-1+k3)/3)<b.values.length)
    const out = new Uint8Array(n)
    for (let i=k2; i<n; i+=2) out[i] |= 1 << a.values[i2+(i+k2)/2]
    for (let i=(3-k3)%3; i<n; i+=3) out[i] |= 1 << b.values[i3+(i+k3)/3]
    if (lo===0n) out[0] = 0
    return out
  }

  // Keep the entire set of possible memories until it becomes a singleton.
  // The true memory belongs to that set since every value is at most four.
  function exact(lo, hi) {
    assert(lo>=0n && lo<=hi)
    if (hi<BigInt(base.length)) return small
    const old = cache.get(hi)
    if (old && old.at<=lo) return old
    for (let pad=96n; ; pad*=2n) {
      const start = lo>pad ? lo-pad : 0n
      const masks = gate(start,hi)
      let count = start ? size : 1
      let prev = memory, next = fresh
      if (start) {
        for (let j=0; j<size; ++j) prev[j]=j
      } else {
        prev[0]=0
        for (let i=0; i<v; ++i) prev[0]=5*prev[0]+base[i]
      }
      let i = v
      while (count>1 && i<masks.length) {
        const f = step[masks[i++]]
        let n = 0
        for (let j=0; j<count; ++j) {
          const s = f[prev[j]]
          if (!seen[s]) { next[n++]=s; seen[s]=1 }
        }
        for (let j=0; j<n; ++j) seen[next[j]]=0
        count=n
        const tmp=next
        next=prev
        prev=tmp
      }
      const at = start+BigInt(i-v)
      if (count!==1 || at>lo) { assert(start>0n); continue }
      const values = new Uint8Array(masks.length-i+v)
      let state=prev[0], tmp=state
      for (let j=v-1; j>=0; --j) {
        values[j]=tmp%5
        tmp=Math.floor(tmp/5)
      }
      for (let j=v; i<masks.length; ++j,++i) {
        state=step[masks[i]][state]
        values[j]=state%5
      }
      const row={at,values}
      cache.set(hi,row)
      return row
    }
  }

  // Stop as soon as all legal memories coalesce. The last unequal
  // outputs, for values and for their zero bits, give both exact times.
  function delay(start, limit) {
    assert(start>=BigInt(v))
    const masks=gate(start,start+BigInt(limit+v-1))
    let s=Array.from(seeds[Number(start%6n)])
    let T=v,F=v
    for (let i=v; i<masks.length && s.length>1; ++i) {
      const f=step[masks[i]]
      let hits=0
      const dest=new Set()
      for (const x of s) {
        const y=f[x]
        dest.add(y)
        hits|=1<<(y%5)
      }
      if (hits & (hits-1)) F=i+1
      if ((hits & 1) && (hits & ~1)) T=i+1
      s=Array.from(dest)
    }
    assert.equal(s.length,1)
    return [T,F]
  }

  // All starts in this range have the same final disagreement e-1.
  // At the right boundary tabulate the pair (digit at e-1, memory after
  // e+v-1). Propagating this table to the left checks every seed at once.
  function commonEnd(lo, n, e) {
    const span=Number(e-lo)
    assert(Number.isSafeInteger(span) && n>0 && n+v<=span)
    const masks=gate(lo,e+BigInt(v-1))
    let after=new Uint16Array(size), before=new Uint16Array(size)
    for (let s=0;s<size;++s) {
      let t=s
      for (let i=span;i<span+v;++i) t=step[masks[i]][t]
      after[s]=5*t+s%5
    }
    const r0=Number(lo%6n)
    for (let i=span-1;i>=v;--i) {
      const f=step[masks[i]]
      for (let j=0;j<size;++j) before[j]=after[f[j]]
      const j=i-v
      if (j<n) {
        const allowed=seeds[(r0+j)%6]
        const first=before[allowed[0]]
        const min=first-first%5
        let dist=0
        for (let k=1;k<allowed.length;++k) {
          const code=before[allowed[k]]
          if (code<min || code>=min+5) throw Error('not settled at '+j)
          dist|=code^first
        }
        if (!dist) throw Error('earlier agreement possible at '+j)
      }
      const tmp=before
      before=after
      after=tmp
    }
    console.log('Checked',n,'successive full times from',span,'down to',span-n+1)
  }
  return {delay,commonEnd}
}

const A = 3n**79n/64n, B = 5n*2n**63n*3n**92n
for (const [u,anchor,offset,previous,next] of [
  [1,A,219353n,[7,26],[3694346,3694354]],
  [2,B,2204474n,[11,16],[3149506,3149508]],
  [2,3n*B,2300981n,[11,25],[3926101,3926109]]
]) {
  const start=anchor-offset
  const {delay,commonEnd}=game(u)
  const prior=delay(start-1n,previous[1])
  const current=delay(start,next[1])
  assert.deepEqual(prior,previous)
  assert.deepEqual(current,next)
  console.log({u,start,prior,current})
  if (anchor===3n*B) {
    const x=(start-1n)/3n
    assert.equal(x*3n,start-1n)
    assert.deepEqual(delay(x,1712028),[1712026,1712028])
    commonEnd(start,3926099,start+3926109n)
    commonEnd(x,Math.floor(3926099/3)+1,x+1712028n)
    const ties=[]
    for (let t=0;t<=3926099;++t) {
      if ((t===0?25:3926110-t)===1712028-Math.floor(t/3)) ties.push(t)
    }
    assert.deepEqual(ties,[3321122,3321123])
    console.log({ties})
  }
}
