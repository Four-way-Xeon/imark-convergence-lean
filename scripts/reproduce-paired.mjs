// Reconstruct the finite proof for IMark.Research.PairedBook23.
// Run from the repository root with Node.js 22+ and Lean's CaDiCaL.
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
const solver=process.argv[2] || 'cadical'
const target='IMark/Research/PairedBook23.lean'

const deviations=[[],[114,118,124],[116,122,126],[124],[114,118,124,128,134,144],[116,122,126,136,142,146,186],[124,164],[114,118,124,164]]
const expected=(p,i)=>[2,3].includes(Math.floor(i/2)%5)!==deviations[p].includes(i)
const cell=(r,i)=>1+256*r+i
const half=(r,i)=>r<5?cell(12,i):cell(r-6,i/2+60)
const third=(r,i)=>cell(r+1,i/3+80)
const select=p=>cell(13,p)
const key=[0], clauses=[]
function add(r,i,j,...lits){
 if(!lits.every(v=>Number.isInteger(v)&&v!==0))throw Error('Invalid atom')
 key.push(1+2048*r+8*i+j)
 clauses.push(lits)
}

for(const r of [0,1,2,3,4,6,7,8,9,10]){
 for(let i=20;i<=220;i++){
  const z=cell(r,i),a=cell(r,i-2),b=cell(r,i-3)
  const options=[z,a,b]
  if(!(i%2))options.push(half(r,i))
  if(!(i%3))options.push(third(r,i))
  add(r,i,0,...options)
  add(r,i,1,-z,-a)
  add(r,i,2,-z,-b)
  if(!(i%2))add(r,i,3,-z,-half(r,i))
  if(!(i%3))add(r,i,4,-z,-third(r,i))
 }
}
for(let p=0;p<8;p++)for(let i=20;i<=220;i+=2)
 add(12+p,i,0,-select(p),expected(p,i)?cell(12,i):-cell(12,i))
add(20,0,0,...Array.from({length:8},(_,p)=>select(p)))
for(let r=0;r<5;r++){
 add(21,r,0,-cell(r,20))
 add(21,r,1,...Array.from({length:39},(_,j)=>cell(r,25+5*j)))
}
const common=[-select(4),-cell(0,149),-cell(0,179),cell(0,200),cell(0,205)]
add(22,0,0,...common,cell(0,120),-cell(1,120))
add(22,0,1,...common,-cell(0,120),-cell(6,179),-cell(6,180))

// CaDiCaL records a sequence of reverse unit propagation steps.
const cnf='p cnf 3600 '+clauses.length+'\n'+clauses.map(c=>c.join(' ')+' 0').join('\n')+'\n'
const run=spawnSync(solver,['-q','--no-binary','--lrat','--plain','--unsat','-','-'],{
 input:cnf,encoding:'utf8',windowsHide:true,maxBuffer:128*1024*1024
})
if(run.error)throw run.error
if(run.status!==20)throw Error('Expected UNSAT, code '+run.status+' '+run.stderr)
const a=[null,...clauses.map(c=>[c,[]])],cnt=clauses.length
let end=0
for(const line of run.stdout.split('\n')){
 if(!/^\d+ -?\d/.test(line))continue
 const row=line.trim().split(/\s+/).map(Number),n=row.indexOf(0)
 const hints=row.slice(n+1,-1)
 if(hints.some(x=>x<=0||x>=row[0]))throw Error('Expected only earlier unit hints')
 end=row[0]
 a[end]=[row.slice(1,n),hints]
}

// Convert each propagation step into a binary resolution derivation.
// Identical resolvents are shared. A subclause of the proposed learned
// clause is sufficient and can shorten subsequent steps.
const refsByClause=new Map(),rows=[],idOf=[]
function intern(lits,ref,sources){
 const c=lits.sort((a,b)=>a-b),k=c.join(',')
 if(refsByClause.has(k))return refsByClause.get(k)
 refsByClause.set(k,rows.length)
 rows.push({c,ref,sources})
 return rows.length-1
}
for(let i=1;i<=cnt;i++)idOf[i]=intern(a[i][0],key[i],[])
for(let i=cnt+1;i<=end;i++){
 if(!a[i])continue
 const [clause,hints]=a[i],blocked=new Set(clause),steps=[]
 let root
 for(const h of hints){
  const id=idOf[h],c=rows[id].c
  if(c.some(x=>blocked.has(-x)))continue
  const unknown=c.filter(x=>!blocked.has(x))
  if(unknown.length>1)throw Error('Non-unit hint '+h)
  if(!unknown.length){root=id;break}
  blocked.add(-unknown[0])
  steps.push([id,unknown[0]])
 }
 if(root===undefined)throw Error('No conflict at '+i)
 const out=new Set(rows[root].c)
 for(const [id,v] of steps.reverse()){
  if(!out.delete(-v))continue
  for(const x of rows[id].c)if(x!==v)out.add(x)
  root=intern([...out],0,[root,id,v])
 }
 if([...out].some(x=>!clause.includes(x)))throw Error('Bad derived clause')
 idOf[i]=root
}

const goal=idOf[end],refs=new Int32Array(rows.length)
refs[goal]=2
for(let i=goal;i>=0;i--){
 if(!refs[i]||rows[i].ref)continue
 const [a,b]=rows[i].sources
 refs[a]++;refs[b]++
}
const cost=[]
for(let i=0;i<=goal;i++){
 const {ref,sources:s}=rows[i]
 const work=ref?1:cost[s[0]]+cost[s[1]]+1
 if(refs[i]&&work>92)refs[i]=2
 cost[i]=refs[i]>1?1:work
}

// The checker expects four hexadecimal digits per signed literal,
// and six per stack instruction, least significant group first.
const word=x=>2*Math.abs(x)+Number(x<0)
function pack(xs,width){
 const out=xs.toReversed().map(x=>{
  const t=x.toString(16).padStart(width,'0')
  if(t.length!==width)throw Error('Instruction overflow')
  return t
 }).join('')
 return '0x'+(out||'0')
}
const books=[],where=[]
function emit(id,out){
 const {ref,sources}=rows[id]
 if(ref){out.push(ref);return}
 if(where[id]!==undefined){out.push(0xe00000+where[id]);return}
 const [a,b,v]=sources
 emit(a,out);emit(b,out);out.push(0xf00000+word(v))
}
for(let i=0;i<=goal;i++){
 if(refs[i]<=1||rows[i].ref)continue
 const code=[]
 emit(i,code)
 if(code.length>4096||rows[i].c.length>256)throw Error('Checker budget')
 where[i]=books.length
 books.push([pack(rows[i].c.map(word),4),pack(code,6)])
}
if(where[goal]!==books.length-1||rows[goal].c.length)throw Error('Not empty')

// Emit a binary lookup tree and split kernel checks into small chunks.
const lines=[
 'import IMark.Research.PairedClause23','','/-!',
 '# Resolution certificate for the five-level diagram','',
 'The '+books.length+' rows use the wide encoding of Transfer14Check.',
 'The low-order group comes first. Codes below E00000 refer to the',
 'input clauses in PairedClause23, those below F00000 to prior rows,',
 'and the remaining codes resolve a pair of opposite literals.',
 '-/','','namespace IMark.Long.Paired23.Local','','open Rank.Transfer.Check',''
]
let page=0
function tree(b,depth=0){
 if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
 const a=tree(b.filter((_,i)=>!(i%2)),depth+1),c=tree(b.filter((_,i)=>i%2),depth+1)
 const r='(.node '+a+'\n  '+c+')'
 if(depth!==5||r.length<1000)return r
 const name='page'+page++
 lines.push('private def '+name+' : Book :=\n  '+r+'\n')
 return name
}
const book=tree(books)
lines.push('private def book : Book :=\n  '+book+'\n')
const chunks=[]
for(let p=0;p<books.length;){
 let q=p,work=0
 while(q<books.length&&work<1000){work+=(books[q][1].length-2)/6;q++}
 const name='part'+chunks.length
 lines.push('set_option maxHeartbeats 10000000 in\nprivate theorem '+name+' : verify wide input book '+p+' '+(q-p)+' = true := by decide +kernel')
 chunks.push({p,q,name})
 p=q
}
function join(part){
 if(part.length===1)return part[0].name
 const n=Math.floor(part.length/2)
 const a=join(part.slice(0,n)),b=join(part.slice(n))
 return '(join (p := '+part[0].p+') (q := '+(part[n].p-part[0].p)+') (r := '+(part.at(-1).q-part[n].p)+') '+a+'\n    '+b+')'
}
lines.push('','private theorem checked : verify wide input book 0 '+books.length+' = true :=\n  '+join(chunks))
lines.push('','theorem impossible {f : Env} (h : ∀ i, Holds f (input i)) : False :=',
 '  contradiction_of_book (n := '+(books.length-1)+') h checked (by decide +kernel)')
lines.push('','end IMark.Long.Paired23.Local','')
const source=lines.join('\n')
if(process.argv.includes('--stdout'))process.stdout.write(source)
else {
 const saved=readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate text differs')
 console.log('All '+books.length+' verified rows match '+target)
}
