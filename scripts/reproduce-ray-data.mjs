// Run with Node.js 22 or newer, without any dependencies.
// The checks use the heap coordinates and the two published score tables.
// Everything else, including the transport bounds, is recomputed here.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

function read(name) {
  return readFileSync(new URL('../IMark/Research/'+name+'.lean',import.meta.url),'utf8')
}

function game(u) {
  const v = 5-u
  const count = 2**v
  const yes = 2**count - 1
  const Word = v === 4 ? Uint16Array : Uint8Array
  const seed = v === 4 ? [0xff00, 0xf0f0, 0xcccc, 0xaaaa] : [0xf0, 0xcc, 0xaa]
  const cache = new Map()

  // Bit q of a word is the zero indicator for the trace whose initial
  // indicators are the binary digits of q, oldest first. The true game
  // is one of these traces. A word equal to 0 or yes is independent of q.
  const base = new Word(100_000)
  base[0] = yes
  for (let i = 1; i < base.length; ++i) {
    const blocked = (i >= u && base[i-u]) || (i >= v && base[i-v]) ||
      (i % 2 === 0 && base[i/2]) || (i % 3 === 0 && base[i/3])
    base[i] = blocked ? 0 : yes
  }
  const small = { from: 0n, at: 0n, bits: base }

  // Each request strictly decreases t. Only the certified suffix
  // [at,t] of the returned interval can be used by a caller.
  function exact(t, width) {
    assert(width >= 1 && BigInt(width) <= t + 1n)
    if (t < BigInt(base.length)) return small
    const old = cache.get(t)
    const at = t + 1n - BigInt(width)
    if (old && old.at <= at) return old
    for (let padding = 240n; ; padding *= 2n) {
      const from = at > padding ? (at - padding) / 6n * 6n : 0n
      const bits = evaluate(from, t)
      let first = bits.length
      while (first && (bits[first-1] === 0 || bits[first-1] === yes)) --first
      const certified = from + BigInt(first)
      if (certified <= at) {
        const result = { from, at: certified, bits }
        cache.set(t, result)
        return result
      }
      assert(from > 0n)
    }
  }

  // Only small differences of heap indices are converted to Number.
  function evaluate(from, t) {
    const n = Number(t - from + 1n)
    assert(Number.isSafeInteger(n) && n >= v)
    const half = exact(t/2n, Number(t/2n - from/2n + 1n))
    const third = exact(t/3n, Number(t/3n - from/3n + 1n))
    assert(half.at <= from/2n && third.at <= from/3n)
    const a = Number(from/2n - half.from), b = Number(from/3n - third.from)
    const p = Number(from % 2n), q = Number(from % 3n)
    assert(a >= 0 && a + Math.floor((n-1+p)/2) < half.bits.length)
    assert(b >= 0 && b + Math.floor((n-1+q)/3) < third.bits.length)
    const bits = new Word(n)
    const initial = from === 0n
    if (initial) bits[0] = yes
    else bits.set(seed)
    for (let i = initial ? 1 : v; i < n; ++i) {
      const h = (p+i) % 2 === 0 ? half.bits[a + (p+i)/2] : 0
      const d = (q+i) % 3 === 0 ? third.bits[b + (q+i)/3] : 0
      if (initial || i >= v) {
        const x = i >= u ? bits[i-u] : 0
        const y = i >= v ? bits[i-v] : 0
        bits[i] = yes ^ (x | y | h | d)
      }
    }
    return bits
  }
  return { yes, exact }
}


// A fresh calculation for each target avoids sharing conclusions across
// batches. The interval test and all coordinates use arbitrary precision.
function targets(u) {
  const id=u===1?'14':'23'
  const start=50_000_000_000_000_000n, width=10_000_000_000_000n
  let prev
  for (let batch=0;batch<10;batch++) {
    const file=read('RayHundred/Rows'+id+'_'+batch)
    const [_,rule,at,list]=file.match(/packedHits%\s+(\d+)\s+(\d+)\s+\[([\d\s,]+)\]/)
    assert.equal(Number(rule),u)
    assert.equal(Number(at),10*batch)
    const coordinates=list.split(',').map(s=>BigInt(s.trim()))
    assert.equal(coordinates.length,10)
    for (const [j,x] of coordinates.entries()) {
      const edge=start+2n*width*BigInt(10*batch+j)
      assert(x>=edge && x<=edge+width)
      if (prev!==undefined) assert(x-prev>=width)
      prev=x
      assert(![u,5-u].includes(Number(x%5n)))
      const g=game(u), w=g.exact(x,1)
      assert.equal(w.bits[Number(x-w.from)],g.yes)
    }
  }
  console.log('RayHundred'+id+' verified 100 separated exceptional zeros')
}

// Recreate the caps from the byte-packed scores, then enforce all scale
// inequalities by monotone iteration. At fixed score and scale, only the
// largest admissible successor matters because both tables are increasing.
function bounds(u) {
  const id=u===1?'14':'23'
  const source=read(u===1?'Transfer14FrontSpec':'PebbleFront23Spec')
  const table=[...source.matchAll(/\| (\d) => (0x[0-9a-f]+)/g)]
  assert.equal(table.length,8)
  const caps=Array(73).fill(0n),sizes=Array(73).fill(0n),fees=Array(73).fill(0n)
  const initial=[]
  for(const [,row,hex] of table) {
    for(let residue=0;residue<30;residue++) {
      const score=Number(BigInt(hex)>>BigInt(8*residue)&255n)
      if(score>72) continue
      const power=2n**BigInt(row)
      if(caps[score]<power) caps[score]=power
      if(row==='0') initial.push(score)
    }
  }
  let changed
  do {
    changed=false
    function raise(table,i,val) {
      if (table[i]<val) {
        table[i]=val
        changed=true
      }
    }
    for(let i=0;i<=72;i++) {
      if (i) {
        raise(sizes,i,sizes[i-1])
        raise(fees,i,fees[i-1])
      }
      if(!caps[i]) continue
      raise(sizes,i,54000n*caps[i])
      for(let k=0;k<=6;k++) {
        const s=Math.min(72,i+8*k-25)
        if(s<0) continue
        const q=3n**BigInt(k)
        const cost=x=>(27n*x+2_000_000n+q-1n)/q
        raise(sizes,i,cost(sizes[s]))
        raise(fees,i,cost(fees[s])+540n*caps[i])
      }
    }
  } while(changed)
  const stored=read('RayTightData').split('namespace Front'+id)[1].split('end Front'+id)[0]
  for(const [name,values,bits] of [['caps',caps,8n],['sizes',sizes,40n],['fees',fees,40n]]) {
    const [,raw]=stored.match(new RegExp(name+' := (0x[0-9a-f]+)'))
    const packed=values.reduceRight((word,v)=>{
      assert(v<(1n<<bits))
      return (word<<bits)|v
    },0n)
    assert.equal(packed,BigInt(raw),name+' mismatch for game '+id)
  }
  const last=Math.max(...initial)
  console.log('RayTight '+id+' tables match, size '+sizes[last]+', error '+fees[last])
}

// Check the sharpness witnesses by scanning the ordinary integer prefix.
function sharpness(u) {
  const [a,b]=u===1?[566,579]:[486153,486167]
  const bits=new Uint8Array(b)
  bits[0]=1
  for(let x=1;x<b;x++) {
    bits[x]=!(bits[x-u] || bits[x-(5-u)] ||
      (x%2===0 && bits[x/2]) || (x%3===0 && bits[x/3]))
  }
  assert.equal(bits.slice(a).reduce((s,t)=>s+t),2)
  console.log('ShortCountsSharp ['+a+','+b+') contains two zeros')
}

for(const u of [1,2]) {
  bounds(u)
  sharpness(u)
  targets(u)
}
