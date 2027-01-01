// Node.js 22+, no npm dependencies. Run at the repository root.
// The optional LRAT search reuses the proof compressor in reproduce-twin.
// The Lean kernel checks the resulting book without the external solver.
import {spawnSync} from 'node:child_process'
import fs from 'node:fs'

const solver=process.argv[2]||'cadical',target='IMark/Research/Edge14Book.lean'
const keys=new Map(),clauses=[]
function add(k,t,q,...c){
 const ref=1+8192*k+8*t+q
 if(t>=1024||q>=8||ref>=0xe00000||c.some(x=>!x||Math.abs(x)>=32768))throw Error([k,t,q,c])
 keys.set(c,ref);clauses.push(c)
}
// A row represents d = 2^i 3^j. Its cell t denotes a true loss
// at the exact quotient (n-t)/d. H is the threshold at n-5.
const H=124, N=700, I=5, J=4
const p=(i,j,t)=>640+1024*(5*i+j)+t
const A=(i,t)=>16+32*i+t%2**i
const B=(j,t)=>208+81*j+t%3**j
for(let i=0;i<=I;i++)for(let j=0;j<=J;j++){
 const row=i*5+j,d=2**i*3**j
 for(let t=0;t<=N;t++){
    let z=p(i,j,t),a=p(i,j,t+d),b=p(i,j,t+4*d),h=p(i+1,j,t),w=p(i,j+1,t)
    if(t+4*d<1024){
      if(i<I&&j<J)add(row,t,0,-A(i,t),-B(j,t),z,a,b,h,w)
      add(row,t,1,-z,-a)
      add(row,t,2,-z,-b)
    }
    if(i<I)add(row,t,3,-z,-h)
    if(j<J)add(row,t,4,-z,-w)
    if(t>0&&t%5===0&&2*H+4>d+2**i+2*t/5)add(row,t,5,-z)
    add(row,t,6,-z,A(i,t))
    add(row,t,7,-z,B(j,t))
 }
}
for(let b=0;b<=1;b++)for(let i=0;i<=(b?J:I);i++){
 const c=b?B:A,D=(b?3:2)**i,k=30+6*b+i
 const choices=Array.from({length:D},(_,r)=>c(i,r))
 add(k,0,0,...choices)
 for(let r=0;r<D;r++){
   if(i>0)add(k,r,1,-c(i,r),c(i-1,r))
   for(let s=0;s<r;s++)add(44+7*r+i,s,b,-c(i,r),-c(i,s))
 }
}
// Each proposed obstruction consists of three signed literals.
const events=[
 [p(0,0,2),p(1,0,4),A(3,0)],
 [p(0,0,0),A(1,0),-p(0,0,2)],
 [p(0,0,0),A(1,0),-p(1,0,4)],
 [p(0,0,0),A(1,1),-p(0,0,3)],
 [p(0,0,0),A(1,1),-p(1,0,1)],
 [p(0,0,2),p(1,0,4),-p(0,1,6)],
 [p(0,0,2),p(1,0,4),-p(1,1,12)],
 [p(0,0,3),p(1,0,1),-p(0,1,9)],
 [p(0,0,3),p(1,0,1),-p(1,1,3)],
 [p(0,0,2),p(1,0,4),p(1,0,0)],
 [p(0,0,2),p(1,0,4),p(2,0,8)],
 [A(2,2),p(1,1,12),-p(1,0,4)],
 [p(0,1,6),p(1,0,4),-p(0,0,2)],
 [A(2,3),p(1,1,3),-p(1,0,1)],
 [p(0,1,9),p(1,1,3),-p(0,0,3)]
]
add(640,0,0,...events.map((_,i)=>i+1))
for(let k=0;k<events.length;k++)events[k].forEach((c,j)=>add(640,k+1,j,-(k+1),c))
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
  for (let pass = 0; pass < 8; pass++) {
    const next = trim(current)
    if (!best || next.cost < best.cost) best = next
    if (next.clauses.length === current.clauses.length) break
    current = next
  }
  return best
}


const reduced=search({names:{length:32768},clauses})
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
const lines=['import IMark.Research.Edge14Clause','','/-!','# A one-sided boundary test for the first game','',
'A leaf stores a clause and a program for the resolution checker.',
'The names of the premises refer to the definitions in Edge14Clause.',
'All '+stop+' derived rows are checked by kernel reduction.','-/','',
'namespace IMark.Long.Edge14','', 'open Rank.Transfer.Check','']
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
lines.push('','end IMark.Long.Edge14'+'','')
const output=lines.join('\n')
if(process.argv.includes('--stats'))console.log({source:output.length,learned:reduced.cost})
else if(process.argv.includes('--stdout'))process.stdout.write(output)
else{
 const saved=fs.readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Certificate text differs')
 console.log('All boundary clauses match '+target)
}
}
