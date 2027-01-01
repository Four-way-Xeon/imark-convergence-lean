// Exact binary deadlines at a run on the progression 6*n+5.
// Rebuild the certificates on Node.js 22+ with CaDiCaL 3.0.1.
// No files are modified. The optional --stdout <case> emits a Lean module.
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'

const args = process.argv.slice(2)
const solver = args.length && !args[0].startsWith('--') ? args.shift() : 'cadical'
// name, smaller step, samples, outcome, updates, modulus
const cases = [
  ['Win14Six',1,6,false,91,36], ['Win14Eight',1,8,false,41,12],
  ['Win23Five',2,5,false,20,12], ['Win23Six',2,6,false,13,6],
  ['Loss23Five',2,5,true,21,2], ['Loss23Six',2,6,true,18,2],
  ['Loss23Seven',2,7,true,12,6]
]
if (args[0] === '--help') {
  console.log('node scripts/reproduce-pulse-merge.mjs [solver] [--stats | --stdout <case>]')
  console.log('Cases', cases.map(c => c[0]).join(' '))
  process.exit(0)
}
if (args.length && !(args.length===1 && args[0]==='--stats') &&
    !(args.length===2 && args[0]==='--stdout' && cases.some(c => c[0]===args[1]))) {
  throw Error('Invalid option. See --help.')
}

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


// Translate the larger 36-case derivation to shared binary resolution.
// Compression errors cannot create a valid input. Lean decodes and
// checks the coordinates again in PulseMergePack.
function resolveBook(result,reduced,names,keys,top,target,residue,spec,args) {
const key=[0,...reduced.clauses.map(c=>{
 const p=keys.get(c)
 const v=Math.floor(p/8), a=Math.floor(v/10000000), b=v%10000000
 if(b>=2048)throw Error('address '+p)
 return 8*(a*2048+b)+p%8
})]
let cnt=reduced.clauses.length
let a=[null,...reduced.clauses.map(c=>[c,[]])]
const stats={idx:0}
const reference=new Map([...reduced.original.keys()].map((id,i)=>[id,i+1]))
for(let {id,clause,deps} of reduced.proof){
  a[id]=[clause,deps.map(d=>reference.get(d)??d)]
  stats.idx=id
}
const dict=new Map(),rows=[],rowFor=[]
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
 if(ref){orig++;continue}
 used++;if(refs[i]>1)learned++,lits+=c.length
 let [a,b]=sources;refs[a]++;refs[b]++
}

// Pack shared subproofs as separately checked backward references.
let books=[],where=[],maxLen=0,maxClause=0
function word(x) {
 const p=names[Math.abs(x)], a=Math.floor(p/10000000), b=p%10000000
 const i=a===0?Math.floor(b/10000):2+a%29
 const here=a===0?b%10000:b
 const start=4*top+target
 const off=here+72-(a===0?start:Math.floor(start*a/top))
 if(off<0||off>=256) throw Error('out of range '+[x,i,p,a,b,off])
 return (x<0?1:0)+2*(1+256*i+off)
}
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
if(where[goal]!==books.length-1||rows[goal].lits.length)throw Error('Final clause')
{
const stop=books.length,work=1300
const mode='Branch'+residue
const lines=['namespace '+mode,'','private abbrev input := Packed.input '+spec,'']
let k=0
function tree(b,n=0){
 if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
 let a=tree(b.filter((_,i)=>!(i%2)),n+1)
 let c=tree(b.filter((_,i)=>i%2),n+1)
 let r='(.node '+a+'\n  '+c+')'
 if(n===6&&r.length>1000){let x='page'+(k++);lines.push('private def '+x+' : Book :=\n  '+r+'\n');return x}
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
{
 lines.push('', 'set_option maxRecDepth 32768 in',
   'private theorem impossible {f : Env} (h : ∀ i, Holds f (input i)) : False :=',
   '  contradiction_of_book (n := '+(stop-1)+') h checked (by decide +kernel)','',
   'theorem pass : Case.Pass '+spec+' :=',
   '  Packed.pass _ (by decide) (fun _ => impossible)')
}
lines.push('','end '+mode,'','private theorem pass'+residue+' : Case.Pass '+spec+' := '+mode+'.pass','')
if(args.includes('--stats'))console.log(mode,books.length,orig,used,maxLen,maxClause)
result.push(...lines)
}
}

for(const [label,u,len,loss,c,d] of cases){
 if(args[0]==='--stdout' && label!==args[1]) continue
 const path='IMark/Research/PulseMerge'+label+'.lean'
 const fast=label==='Win14Six'
 const lines=['import IMark.Research.PulseMerge'+(fast?'Pack':'Assemble'),'',
   '/-!','Kernel replay for '+label+' across all '+d+' possible starting residues.',
   'The free quotient is a natural number. Rebuild using reproduce-pulse-merge.mjs.','-/','',
   'namespace IMark.Long.Pulse.Sixth.Merge.'+label,'',fast?'open Rank.Transfer.Check':'open ResidueHits','']
 let count=0,cost=0
 for(let r=0;r<d;r++) {
 const width=60, base=4, top=6*d, target=6*r+5, v=5-u
 const limit=Math.max(c,6*(len-1)+4)
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t) {
  // A point encodes a*k+(base*a+t), with k the quotient less base.
  const code=10000000*a+(base*a+t)
  if (!index.has(code)){ index.set(code,names.length); names.push(code) }
  return index.get(code)
 }
 function add(k,...c){ keys.set(c,k); clauses.push(c) }
 for (let a=1;a<=top;a++) {
  if (top%a) continue
  const center=Math.floor(target*a/top)
  for (let t=Math.max(center-width,5-base*a);t<=center+Math.floor(limit*a/top)+width;t++) {
   const z=p(a,t),x=p(a,t-u),y=p(a,t-5+u),k=8*names[z],moves=[z,x,y]
   add(k+2,-z,-x)
   add(k+3,-z,-y)
   for (const divisor of [2,3]) {
    if (a%divisor!==0 || t%divisor!==0) continue
    const q=p(a/divisor,t/divisor)
    add(k+2+divisor,-z,-q)
    moves.push(q)
   }
   if (a%6===0) add(k+6,...moves)
  }
 }
 for (let i=0;i<len;i++) add(8*i+1,(loss?1:-1)*p(top,target+6*i))

 // On slope zero, b indexes a prediction. 10000+b indexes a
 // discrepancy between that prediction and the actual outcome.
 const pred=t=>p(0,base*top+target+t)
 const miss=t=>p(0,10000+base*top+target+t)
 for(let i=0;i<c;i++){
   const t=target+i,z=pred(i),x=pred(i-u),y=pred(i-v)
   const k=8*names[z],moves=[z,x,y]
   add(k+2,-z,-x)
   add(k+3,-z,-y)
   for(const divisor of [2,3]){
     if(t%divisor!==0) continue
     const q=p(top/divisor,t/divisor)
     add(k+2+divisor,-z,-q)
     moves.push(q)
   }
   add(k+6,...moves)
 }
 const some=[]
 for(let j=0;j<v;j++){
   const i=c-v+j,m=miss(i),x=p(top,target+i),y=pred(i)
   add(8*(1+2*j)+7,-m,x,y)
   add(8*(2+2*j)+7,-m,-x,-y)
   some.push(m)
 }
 add(7,...some)
 const reduced=search({names,clauses}), db=new Map(), steps=[]
 if(fast) {
   const spec='⟨'+[u,len,loss,c,d,r].join(',')+'⟩'
   resolveBook(lines,reduced,names,keys,top,target,r,spec,args)
   count+=reduced.proof.length;cost+=reduced.cost
   continue
 }
 const literal=x=>2*names[Math.abs(x)]+(x<0?1:0)
 for(const {id,clause,deps} of reduced.proof){
  const hints=deps.map(d=>reduced.original.has(d)?keys.get(reduced.original.get(d)):8*(steps.length-1-db.get(d)))
  const learned=clause.map(literal)
  if(hints.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('Bad reference')
  db.set(id,steps.length)
  const chunks=[]
  for(let i=0;i<hints.length;i+=8)chunks.push(hints.slice(i,i+8).join(','))
  steps.push('(['+learned.join(',')+'],['+chunks.join(',\n      ')+'])')
 }

 count+=steps.length;cost+=reduced.cost
 const spec='⟨'+[u,len,loss,c,d,r].join(',')+'⟩'
 lines.push('set_option maxRecDepth 4096 in','private def data'+r+' : List Step := [','  '+steps.join(',\n  ')+']','',
   'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
   'private theorem pass'+r+' : Case.Pass '+spec+' :=',
   '  Case.sound _ (data := data'+r+') (by decide) (by decide +kernel)','')
 }
 lines.push('theorem bound : Deadline '+u+' '+len+' '+loss+' '+c+' := by',
   '  apply collect '+d+' (by decide) (by decide +kernel) _ (by decide)',
   '  intro r lt','  match r with')
 for(let r=0;r<d;r++) lines.push('  | '+r+' => exact pass'+r)
 lines.push('  | n+'+d+' => omega','','end IMark.Long.Pulse.Sixth.Merge.'+label,'')
 const source=lines.join('\n')
 if(args[0]==='--stats')console.log({label,count,cost,bytes:source.length})
 else if(args[0]==='--stdout')process.stdout.write(source)
 else {
   const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
   if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs: '+path)
   console.log('Verified '+path)
 }
}
