// Node.js 22+ with the path to CaDiCaL as the first argument.
// By default, verify the checked-in certificate text without writing files.
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const solver=process.argv[2]||'cadical'
const keys=new Map(),clauses=[]
function add(key,...c){keys.set(c,key);clauses.push(c)}
const target='IMark/Research/Neighbours23LeftBook.lean'
const A=7,B=6,W=1450,tail=100,n=(A+1)*(B+1)
const width=r=>Math.min(W,tail+Math.floor(W/(2**(A-Math.floor(r/(B+1)))*3**(B-r%(B+1)))))
const offset=[0]
for(let r=0;r<n;r++)offset.push(offset.at(-1)+4+width(r))
const p=(r,t)=>{
 if(t+offset[r]>=offset[r+1])throw Error('Exceeded width '+r+' '+t)
 return 1+offset[r]+t
}
for(let r=0;r<n;r++){
 let j=r%(B+1)
 const label=1+8*(r*2048+1)
 add(label+5,p(r,1))
 add(label+6,-p(r,2))
 add(label+7,-p(r,3))
 if(r===8)add(label+32+5,p(r,5))
 if(r<B+1||j===0)continue
 for(let t=1;t<=width(r);t++){
  const key=1+8*(r*2048+t)
  const z=p(r,t),a=p(r,t+2),b=p(r,t+3)
  let c=[z,a,b]
  add(key+1,-z,-a)
  add(key+2,-z,-b)
  if(t%2===0){let x=p(r-B-1,t/2);c.push(x);add(key+3,-z,-x)}
  if(t%3===0){let x=p(r-1,t/3);c.push(x);add(key+4,-z,-x)}
  add(key,...c)
 }
}
if(process.argv.includes('--stats'))console.log({max:offset.at(-1),offset:'0x'+offset.toReversed().map(x=>x.toString(16).padStart(4,'0')).join('')})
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


const reduced=search({names:{length:offset.at(-1)+1},clauses})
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
const lines=['import IMark.Research.Neighbours23LeftClause','','/-!',
'# An absent zero to the left of a full left-neighbour grid','',
'The resolution proof uses '+stop+' intermediate clauses. The input',
'addresses are decoded in Neighbours23LeftClause. Each row is checked',
'by reduction in the Lean kernel.','-/','',
'namespace IMark.Long.Neighbours23.LeftTest','', 'open Rank.Transfer.Check','']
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
lines.push('','end IMark.Long.Neighbours23.LeftTest','')
const output=lines.join('\n')
if(process.argv.includes('--stats'))console.log({source:output.length,learned:reduced.cost})
else if(process.argv.includes('--stdout'))process.stdout.write(output)
else{
 const saved=fs.readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Certificate text differs')
 console.log('All left-grid clauses match '+target)
}
}
