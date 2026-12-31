// From the repository root, run under Node.js 22+ with the path to
// CaDiCaL and the game number (14 or 23) as arguments.
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const solver=process.argv[2]||'cadical',game=Number(process.argv[3])
if(![14,23].includes(game))throw Error('Expected 14 or 23')
const u=Math.floor(game/10),v=game%10
const target='IMark/Research/OneBitBook'+game+'.lean'
const [B,L,T,H,extra]=[36,60,36,0,0]
const D=2**v,top=D-1,J=7425
const keys=new Map(),clauses=[]
function add(key,...c){keys.set(c,key);clauses.push(c)}
const Z=(d,i)=>1+d*256+i+4
const E=i=>J+1+28*256+i+4
const gate=j=>2*J+1+j
const pick=(j,k)=>2*J+257+16*j+k
const mode=i=>2*J+2305+i
const phase=i=>2*J+2310+i
const code=(g,t)=>1+65536*g+t
// Both grid origins are multiples of B. Columns below index four in
// the Lean representation store the preceding four heaps.
for(const back of [0,1]){
 const ds=[0,1,2,3,4,6,9,12,18,27].filter(d=>(back||d>0)&&(d<2||B%d===0))
 const cap=L+H+(back?T-1:0)+v+extra
 for(const d of ds){
  const e=d||1
  for(let t=0;t*e<cap;t++){
    const z=J*back+Z(d,t),r=J*back+Z(d,t-u),s=J*back+Z(d,t-v)
    const tag=code(back,2048*d+8*(t+4))
    const opts=[z,r,s]
    let known=true
    for(const p of [2,3]){
      if(B%(e*p)===0&&t%p!==0)continue
      if(!ds.includes(e*p)){known=false;continue}
      const y=J*back+Z(e*p,t/p)
      opts.push(y)
      add(tag+1+p,-z,-y)
    }
    if(known)add(tag,...opts)
    add(tag+1,-z,-r)
    add(tag+2,-z,-s)
  }
 }
}
for(let i=0;i<L+H+T-1+v;i++){
 const x=J+Z(0,i),y=J+Z(1,i),z=E(i),tag=code(2,8*(i+4))
 add(tag,-x,-y,-z)
 add(tag+1,-x,y,z)
 add(tag+2,x,-y,z)
 add(tag+3,x,y,-z)
 if(i<=L+H+T-1)add(tag+4,...Array.from({length:v},(_,k)=>E(i+k)))
}
for(let j=0;j<=L;j++){
 let i=H+j,n=i+v
 if(j<L){
   const inputs=[]
   for(let p of [2,3])if(n%p===0){
     let y=Z(p,n/p)
     inputs.push(y)
     add(code(3,4*j+p),-y,gate(j))
   }
   add(code(3,4*j),-gate(j),...inputs)
 }
 for(let k=0;k<D;k++){
   const z=pick(j,k)
   if(j<L)for(let b=0;b<2;b++){
     const out=Number(!(b||((k>>(u-1))&1)||((k>>(v-1))&1)))
     const y=pick(j+1,(k*2)%D+out)
     const tag=code(4,64*j+4*k+2*b),neg=b?-gate(j):gate(j)
     add(tag,neg,-z,y);add(tag+1,neg,z,-y)
   }
   add(code(5,16*j+k),-z,...Array.from({length:v},(_,p)=>{
     let y=Z(1,i+v-1-p)
     return ((k>>p)&1)?-y:y
   }))
 }
 add(code(6,j),...Array.from({length:D},(_,k)=>pick(j,k)))
}
for(let r=0;r<T;r++)for(let j=0;j<L;j++){
 const x=pick(j,top),y=pick(j,0),z=pick(j+1,top),d=E(H+j+r)
 const tag=code(7,1024*r+8*j)
 add(tag,-phase(r),-d,mode(1),mode(2),-x)
 add(tag+1,-phase(r),-d,-mode(1),-x,y)
 add(tag+2,-phase(r),-d,-mode(1),x,-y)
 add(tag+3,-phase(r),-d,-mode(2),-x,z)
 add(tag+4,-phase(r),-d,-mode(2),x,-z)
}
add(code(8,0),...Array.from({length:T},(_,r)=>phase(r)))
// Keep only clauses used to prove the empty clause, tracing their
// dependencies in reverse order through the LRAT proof.
function trim({ names, clauses }) {
  const input = 'p cnf ' + (names.length-1) + ' ' + clauses.length + '\n'
    + clauses.map(c => c.join(' ') + ' 0\n').join('')
  const run = spawnSync(solver, ['-q', '--no-binary', '--lrat', '-', '-'], {
    input, encoding: 'utf8', windowsHide: true, maxBuffer: 64 * 1024 * 1024
  })
  if (run.error) throw run.error
  if (run.status !== 20) throw Error('Expected UNSAT, exit ' + run.status + ' ' + run.stderr)
  const rows = run.stdout.split('\n').filter(x => /^\d+ -?\d/.test(x))
    .map(x => x.trim().split(/\s+/).map(Number))
  const needed = new Set([rows.at(-1)[0]])
  const proof = []
  let cost = 0
  for (const row of rows.reverse()) {
    const id = row[0]
    if (!needed.delete(id)) continue
    const end = row.indexOf(0)
    const deps = row.slice(end+1, -1)
    for (const j of deps) {
      if (j <= 0 || j >= id) throw Error('Expected earlier RUP hints')
      needed.add(j)
    }
    proof.push({ id, clause: row.slice(1, end), deps })
    cost += deps.length
  }
  const original = new Map([...needed].map(j => [j, clauses[j-1]]))
  return { names, clauses: [...original.values()], original, proof: proof.reverse(), cost }
}

function search(problem) {
  let current = trim(problem)
  let best
  for (let pass = 0; pass < 3; pass++) {
    const next = trim(current)
    if (!best || next.cost < best.cost) best = next
    if (next.clauses.length === current.clauses.length) break
    current = next
  }
  return best
}


const reduced=search({names:{length:17501},clauses})
const key=[0,...reduced.clauses.map(c=>keys.get(c))]
let cnt=reduced.clauses.length
let a=[null,...reduced.clauses.map(c=>[c,[]])]
const stats={idx:0},kindTally={}
const reference=new Map([...reduced.original.keys()].map((id,i)=>[id,i+1]))
for(let {id,clause,deps} of reduced.proof){
  a[id]=[clause,deps.map(d=>reference.get(d)??d)]
  stats.idx=id
}
const dict=new Map(),rows=[],origRefs=[],rowFor=[],tagged=[]
let operations=0,raw=0,ruphints=0
function intern(lits,ref,sources){
 let m=lits.sort((x,y)=>x-y),k=m.join(',')
 let old=dict.get(k)
 if(old!==undefined)return old
 let n=rows.length
 dict.set(k,n);rows.push({lits:m,ref,sources});return n
}
for(let i=1;i<=cnt;i++)rowFor[i]=intern(a[i][0],i,[])
for(let i=cnt+1;i<a.length;i++){
 if(!a[i])continue
 let [c,h]=a[i],seen=new Set(c),steps=[],root
 ruphints+=h.length
 for(let b of h){
   let old=rowFor[b],row=rows[old],l=0
   for(let t of row.lits)if(!seen.has(t)){
    if(l!==0){let good=row.lits.some(x=>seen.has(-x));if(good){l=NaN;break}
     throw Error('nonunit '+b+' in '+i+' '+row.lits+' vs '+[...seen])}
    l=t
   }
   if(Number.isNaN(l))continue
   if(l===0){root=old;break}
   if(seen.has(-l))continue
   seen.add(-l);steps.push([old,l]);raw++
 }
 if(root===undefined)throw Error('noclash '+i+' '+c+' '+h)
 let out=new Set(rows[root].lits)
 for(let k=steps.length-1;k>=0;k--){
  let [r,l]=steps[k]
  if(out.has(-l)){
   out.delete(-l);for(let t of rows[r].lits)if(t!==l)out.add(t)
   root=intern([...out],0,[root,r,l]);operations++
  }
 }
 if([...out].some(x=>!c.includes(x)))throw Error('non-subset at '+i)
 rowFor[i]=root
}
let goal=rowFor[stats.idx],refs=new Int32Array(rows.length),used=0,orig=0,learned=0,lits=0
refs[goal]=2
for(let i=rows.length-1;i>=0;i--){
 let {ref,sources,lits:c}=rows[i]
 if(!refs[i])continue
 if(ref){orig++;let g=Math.floor((key[ref]-1)/65536);kindTally[g]=(kindTally[g]||0)+1;continue}
 used++;if(refs[i]>1)learned++,lits+=c.length
 let [a,b]=sources;refs[a]++;refs[b]++
}

// Pack shared subproofs as separately checked backward references.
let books=[],where=[],maxLen=0,maxClause=0
function word(x){return (x<0?1:0)+2*Math.abs(x)}
function pack(data,n){
 return '0x'+(data.toReversed().map(x=>{
  let s=x.toString(16).padStart(n,'0')
  if(s.length!==n)throw Error('Overflow')
  return s
 }).join('')||'0')
}
function emit(k,s){
 const {ref,sources}=rows[k]
 if(ref){s.push(key[ref]);return}
 if(where[k]!==undefined){s.push(0xe00000+where[k]);return}
 let [x,y,l]=sources
 emit(x,s);emit(y,s);s.push(0xf00000+word(l))
}
let costs=[]
for(let i=0;i<=goal;i++){
 let {ref,sources:s}=rows[i]
 let cost=ref?1:costs[s[0]]+costs[s[1]]+1
 if(refs[i]&&cost>92)refs[i]=2
 if(refs[i]&&rows[i].lits.length>240)refs[i]=1
 costs[i]=refs[i]>1?1:cost
}
for(let i=0;i<=goal;i++){
 if(refs[i]<=1||rows[i].ref)continue
 let code=[]
 emit(i,code)
 const clause=rows[i].lits.map(word)
 if(books.length>=1048576 || code.length>4096 || clause.length>256)throw Error('Size: '+code.length+', '+clause.length)
 where[i]=books.length
 books.push([pack(clause,4),pack(code,6)])
 maxLen=Math.max(maxLen,code.length)
 maxClause=Math.max(maxClause,clause.length)
}
if(process.argv.includes('--stats'))console.log({books:books.length,inputs:cnt,used,orig,learned,lits,maxLen,maxClause})
if(where[goal]!==books.length-1||rows[goal].lits.length)throw Error('Final clause')
{
const stop=books.length,work=1300
const lines=['import IMark.Research.OneBitClause','','/-!','# A one-bit test for game '+game,'',
'A leaf stores a clause and a program for the resolution checker.',
'The names of the premises refer to the definitions in OneBitClause.',
'All '+stop+' derived rows are checked by kernel reduction.','-/','',
'namespace IMark.Long.OneBit.Game'+game,'', 'open Rank.Transfer.Check','', 'private def input := Plan.input row'+game,' ' .trim()]
let k=0
function tree(b,n=0){
 if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
 let a=tree(b.filter((_,i)=>!(i%2)),n+1)
 let c=tree(b.filter((_,i)=>i%2),n+1)
 let r='(.node '+a+'\n  '+c+')'
 if(n===8&&r.length>1000){let x='page'+(k++);lines.push('private def '+x+' : Book :=\n  '+r+'\n');return x}
 return r
}
let book=tree(books)
lines.push('private def book : Book :=\n  '+book+'\n')
let chunks=[],p=0
while(p<stop){
 let q=p,s=0
 while(q<stop&&s<work){s+=(books[q][1].length-2)/6;q++}
 let nm='part'+chunks.length
 lines.push('set_option maxHeartbeats 5000000 in\nprivate theorem '+nm+' : verify wide input book '+p+' '+(q-p)+' = true := by decide +kernel')
 chunks.push({p,q,nm});p=q
}
function glue(c){
 if(c.length===1)return c[0].nm
 let n=Math.floor(c.length/2)
 let a=glue(c.slice(0,n)),b=glue(c.slice(n))
 return '(join (p := '+c[0].p+') (q := '+(c[n].p-c[0].p)+') (r := '+(c.at(-1).q-c[n].p)+') '+a+'\n    '+b+')'
}
lines.push('','private theorem checked : verify wide input book 0 '+stop+' = true :=\n  '+glue(chunks))
if(stop===books.length){
 lines.push('', 'set_option maxRecDepth 32768 in',
   'theorem impossible {f : Env} (h : ∀ i, Holds f (input i)) : False :=',
   '  contradiction_of_book (n := '+(stop-1)+') h checked (by decide +kernel)')
}
lines.push('','end IMark.Long.OneBit.Game'+game,'')
const output=lines.join('\n')
if(process.argv.includes('--stats'))console.log({source:output.length,learned:reduced.cost})
else if(process.argv.includes('--stdout'))process.stdout.write(output)
else{
 const saved=fs.readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Certificate text differs')
 console.log('All single-bit clauses match '+target)
}
}
