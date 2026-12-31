// Node.js 22+, no npm dependencies. Run at the repository root.
// The proof compressor is shared in design with the score certificates.
// The external search is optional. Lean checks every step independently.
import {spawnSync} from 'node:child_process'
import fs from 'node:fs'
// Supply the CaDiCaL executable followed by either 14 or 23.
const solver=process.argv[2]||'cadical',game=process.argv[3]
if(game!=='14'&&game!=='23')throw Error('Expected game 14 or 23')
const [u,v,W,I,J]=game==='14'?[1,4,60,3,2]:[2,3,138,4,4]
const target='IMark/Research/TwinSixBook'+game+'.lean'
const keys=new Map(),clauses=[],mapping=new Map(),sig=[null]
function add(k,i,j,...c){
 const ref=1+32768*k+64*i+j
 if(i>=512||j>=64||ref>=0xe00000||c.some(x=>!x||Math.abs(x)>=32768))throw Error([k,i,j,c])
 c=c.map(x=>{
   let y=Math.abs(x)
   if(!mapping.has(y)){mapping.set(y,sig.length);sig.push(y)}
   return Math.sign(x)*mapping.get(y)
 })
 keys.set(c,ref);clauses.push(c)
}
const p=(r,t)=>1+320*(r===36?0:r)+t
const clock=(r,d,s)=>1+320*r+(d===2?310:312)+s
const pair=i=>23041+i,mark=i=>23061+i
const rho=(r,i,d)=>clock(r,d,(d-i%d)%d)
const cell=(r,i,d)=>p(r+(d===2?6:1),154-150/d+Math.ceil(i/d))
for(let side=0;side<2;side++)for(let h=0;h<=I;h++)for(let j=0;j<=J;j++){
 let r=36*side+6*h+j,A=h<I,B=j<J
 for(let d of [2,3]){
   let E=Array.from({length:d},(_,i)=>clock(r,d,i))
   add(72,r,d,...E)
   for(let i=0;i<d;i++)for(let j=0;j<i;j++)add(72,r,4+d*9+3*i+j,-E[i],-E[j])
 }
 for(let s=0;s<6;s++){
   if(A)add(72,r,40+s,-clock(r,2,s%2),-clock(r+6,3,Math.floor(s/2)),clock(r,3,s%3))
   if(B)add(72,r,50+s,-clock(r,3,s%3),-clock(r+1,2,Math.floor(s/3)),clock(r,2,s%2))
 }
 let R=Math.max(10,Math.min(150,Math.ceil(W/2**h/3**j)+2))
 for(let i=150-R;i<=150+R;i++){
   let z=p(r,i+4),a=p(r,i+4-u),b=p(r,i+4-v)
   let e=rho(r,i,2),f=rho(r,i,3),x=cell(r,i,2),y=cell(r,i,3)
   add(r,i,0,-z,-a);add(r,i,1,-z,-b)
   if(A)add(r,i,2,-z,-e,-x)
   if(B)add(r,i,3,-z,-f,-y)
   add(r,i,4,z,a,b,e,f)
   if(A)add(r,i,5,z,a,b,x,f)
   if(B)add(r,i,6,z,a,b,e,y)
   if(A&&B)add(r,i,7,z,a,b,x,y)
 }
}
for(let s=0;s<6;s++)add(73,s,0,-clock(0,2,s%2),-clock(36,2,s%2),-clock(0,3,s%3),-clock(36,3,s%3))
for(let i=0;i<=9;i++){
 let z=pair(i),q=Array.from({length:4},(_,j)=>p(0,142+i+5*j))
 let j=0
 for(let a=0;a<4;a++)for(let b=0;b<a;b++)add(74,i,j++,z,-q[a],-q[b])
 for(let a=0;a<4;a++)add(74,i,j++,-z,...q.filter((x,b)=>a!==b))
}
for(let i=0;i<=5;i++){
 let z=mark(i),a=pair(i+2-u),b=pair(i+2+u)
 add(75,i,0,z,-a,-b);add(75,i,1,-z,a);add(75,i,2,-z,b)
 if(i>=1&&i<=4)add(75,i,3,-z,mark(0))
}
for(let i=0;i<4;i++)add(76,i,0,-mark(0),-mark(5),p(0,154),i%2===0?rho(0,150,2):cell(0,150,2),i<2?rho(0,150,3):cell(0,150,3))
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


const reduced=search({names:sig,clauses})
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
function word(x){return (x<0?1:0)+2*sig[Math.abs(x)]}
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
const lines=['import IMark.Research.TwinSixClause','','/-!','# Modulo-six detection for subtraction pair '+u+', '+v+'','',
'A leaf stores a clause and a program for the resolution checker.',
'The names of the premises refer to the definitions in TwinSixClause.',
'All '+stop+' derived rows are checked by kernel reduction.','-/','',
'namespace IMark.Long.TwinSix','', 'open Rank.Transfer.Check','']
let k=0
function tree(b,n=0){
 if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
 let a=tree(b.filter((_,i)=>!(i%2)),n+1)
 let c=tree(b.filter((_,i)=>i%2),n+1)
 let r='(.node '+a+'\n  '+c+')'
 if(n===9&&r.length>1000){let x='page'+(k++);lines.push('private def '+x+' : Book :=\n  '+r+'\n');return x}
 return r
}
let book=tree(books)
lines.push('private def book : Book :=\n  '+book+'\n')
let chunks=[],p=0
while(p<stop){
 let q=p,s=0
 while(q<stop&&s<work){s+=(books[q][1].length-2)/6;q++}
 let nm='part'+chunks.length
 lines.push('set_option maxHeartbeats 5000000 in\nprivate theorem '+nm+' : verify wide (input '+u+' '+v+') book '+p+' '+(q-p)+' = true := by decide +kernel')
 chunks.push({p,q,nm});p=q
}
function glue(c){
 if(c.length===1)return c[0].nm
 let n=Math.floor(c.length/2)
 let a=glue(c.slice(0,n)),b=glue(c.slice(n))
 return '(join (p := '+c[0].p+') (q := '+(c[n].p-c[0].p)+') (r := '+(c.at(-1).q-c[n].p)+') '+a+'\n    '+b+')'
}
lines.push('','private theorem checked : verify wide (input '+u+' '+v+') book 0 '+stop+' = true :=\n  '+glue(chunks))
if(stop===books.length){
 lines.push('', 'set_option maxRecDepth 32768 in',
   'theorem impossible'+game+' {f : Env} (h : ∀ i, Holds f (input '+u+' '+v+' i)) : False :=',
   '  contradiction_of_book (n := '+(stop-1)+') h checked (by decide +kernel)')
}
lines.push('','end IMark.Long.TwinSix'+'','')
const output=lines.join('\n')
if(process.argv.includes('--stats'))console.log({source:output.length,learned:reduced.cost})
else if(process.argv.includes('--stdout'))process.stdout.write(output)
else{
 const saved=fs.readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Certificate text differs')
 console.log('All modulo-six clauses match '+target)
}
}
