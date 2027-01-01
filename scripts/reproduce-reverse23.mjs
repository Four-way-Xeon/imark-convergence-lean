// Run with Node.js 22+ from the project root. The resolution compressor
// is shared in design with scripts/reproduce-twin.mjs.
import {spawnSync} from 'node:child_process'
import fs from 'node:fs'
import {fileURLToPath} from 'node:url'

const binary = fileURLToPath(new URL('../.tools/lean-4.37.1-windows/bin/cadical.exe',import.meta.url))
const solver = process.argv.slice(2).find(x => !x.startsWith('--'))
  || (fs.existsSync(binary) ? binary : 'cadical')
const target = fileURLToPath(new URL('../IMark/Research/Reverse23Proof.lean',import.meta.url))

// Rows i,j encode heaps at 2^i 3^j times the base. Atoms 5000..5046
// are Boolean wires. The goal clauses require a wrong answer.
const H=60, size=128
const atom=(r,t)=>2+r*size+t
const ref=(r,t,j)=>1+32768*r+128*t+j
function make(tags){
 const keys=new Map(), clauses=[]
 function add(k,t,j,...c){keys.set(c,ref(k,t,j));clauses.push(c);return c}
 for(let r=0;r<36;r++){
   let i=Math.floor(r%36/6), j=r%6
   if(i<1||j<1||i+j>9)continue
   let b=Math.min(H,(2**i)*(3**j))
   for(let t=H-b+3;t<=H+b;t++){
     let z=atom(r,t),opts=[atom(r,t-2),atom(r,t-3),
       t%2===0?atom(r-6,30+t/2):1,t%3===0?atom(r-1,40+t/3):1]
     add(r,t,0,z,...opts)
     opts.forEach((x,s)=>add(r,t,s+1,-z,-x))
   }
 }
 add(37,0,0,-1);add(37,0,1,-5000);add(37,0,2,5001)
 add(37,0,3,atom(28,H-1),5046);add(37,0,4,-atom(28,H-1),-5046)
 const program=[[16,1,0],[5,2,0],[17,3,2],[15,4,3],[0,5,2],[17,2,3],[15,4,7],[0,0,8],[3,6,9],[4,10,0],[2,11,0],[9,1,12],[8,13,1],[4,1,0],[9,1,15],[8,16,1],[1,14,17],[9,0,1],[8,16,19],[14,18,20],[9,1,0],[16,0,1],[17,23,1],[7,1,24],[9,25,1],[6,26,1],[8,22,27],[2,15,0],[9,25,29],[8,30,19],[14,28,31],[11,21,32],[14,17,20],[13,33,34],[15,24,0],[4,36,0],[9,0,29],[8,29,38],[14,37,39],[11,0,40],[14,17,39],[11,34,42],[13,41,43],[12,35,44],[10,45,0]]
 for(let a=0;a<program.length;a++){
   let i=2+a,[k,l,h]=program[a],[r,t]=tags[k],s=atom(r,H+t),z=5000+i
   add(36,i,0,-s,-z,5000+h)
   add(36,i,1,-s,z,-(5000+h))
   add(36,i,2,s,-z,5000+l)
   add(36,i,3,s,z,-(5000+l))
 }
 return {keys,clauses,names:{length:5047}}
}
// Keep only the premises and inferences needed for the empty clause.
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


const problem=make([[29,-26],[29,3],[29,9],[29,10],[29,12],[29,30],[34,-28],[34,-24],[34,-11],[34,-6],[34,-2],[34,0],[34,1],[34,2],[34,10],[34,18],[34,22],[34,34]])
const {keys}=problem
const reduced=search(problem)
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
const lines=['import IMark.Research.Reverse23Program','','/-!','# Checking the 45 decision nodes against the game','',
'A leaf stores a clause and a program for the resolution checker.',
'The names of the premises refer to the definitions in Reverse23Program.',
'All '+stop+' derived rows are checked by kernel reduction.','-/','',
'namespace IMark.Long.Reverse23.Program','', 'open Rank.Transfer.Check','']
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
lines.push('','end IMark.Long.Reverse23.Program'+'','')
const output=lines.join('\n')
if(process.argv.includes('--stats'))console.log({source:output.length,learned:reduced.cost})
else if(process.argv.includes('--stdout'))process.stdout.write(output)
else{
 const saved=fs.readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Certificate text differs')
 console.log('The reverse decoder certificate matches '+target)
}
}
