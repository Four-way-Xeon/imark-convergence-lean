// Node 22+. Run from the repository root with Lean's CaDiCaL path.
// Default mode only compares the Lean book. --write-new is exclusive.
// Each panel has its own multiple of 36 as its origin. The solver sees
// no relationship between the genuine division inputs of the two games.
import {spawnSync} from 'node:child_process'
import {readFileSync,writeFileSync} from 'node:fs'
const solver=process.argv[2]||'cadical'

function problem(which) {
 const B=36,T=62
 const J=7425,key=[0],clauses=[]
 const Z=(k,d,t)=>J*k+1+d*256+t+4
 const E=(k,t)=>J*k+1+28*256+t+4
 const add=(n,...c)=>{key.push(n);clauses.push(c)}
 for(let k of [0,1]){
  const u=1+k,v=5-u
  const cover=Math.max(T+v,66)
  const rows=[0,1,2,3,4,6,9,12,18,27].filter(d=>d<=1||B%d===0)
  for(let d of rows){
   let e=d||1
   for(let t=0;t*e<cover;t++){
    let z=Z(k,d,t),r=Z(k,d,t-u),s=Z(k,d,t-v)
    let tag=1+k*65536+d*2048+8*(t+4)
    let opts=[z,r,s],know=true
    add(tag+1,-z,-r);add(tag+2,-z,-s)
    for(let p of [2,3]){
     if(B%(e*p)===0&&t%p!==0)continue
     if(!rows.includes(e*p)){know=false;continue}
     let y=Z(k,e*p,t/p)
     opts.push(y)
     add(tag+1+p,-z,-y)
    }
    if(know)add(tag,...opts)
   }
  }
  for(let i=0;i<cover;i++){
   let a=Z(k,0,i),b=Z(k,1,i),y=E(k,i),tag=1+(k+2)*65536+8*(i+4)
   add(tag,-a,-b,-y)
   add(tag+1,-a,b,y)
   add(tag+2,a,-b,y)
   add(tag+3,a,b,-y)
   if(i<=T)add(tag+4,...Array.from({length:v},(_,j)=>E(k,i+j)))
  }
 }
 for(let i=65;i>=34;i--){
  let tag=1+4*65536+i-34
  add(tag,(which&2)?-E(0,i):E(0,i),(which&1)?-E(1,i):E(1,i))
 }
 return {key,clauses}
}
function reduce({key,clauses}){
  const cnt=clauses.length
  const input='p cnf 15000 '+cnt+'\n'+clauses.map(c=>c.join(' ')+' 0\n').join('')
  const sat=spawnSync(solver,['-q','-','-','--lrat','--no-binary','--plain','--unsat','--seed=0'],
    {input,encoding:'utf8',windowsHide:true,maxBuffer:64*1024*1024})
  if(sat.error)throw sat.error
  if(sat.status!==20)throw Error('Expected UNSAT, exit '+sat.status+' '+sat.stderr)
  // Keep reverse unit propagation steps and expand them into binary resolutions.
  const a=[null,...clauses.map(c=>[c.slice(),[]])]
  const proof=sat.stdout.trim().split(/\r?\n/).filter(line=>/^\d+ -?\d/.test(line))
  let goalId
  for(let line of proof){
    const b=line.trim().split(' ').map(Number),j=b.indexOf(0)
    const h=b.slice(j+1,-1)
    if(h.some(x=>x<=0))throw Error('Expected positive hints')
    goalId=b[0]
    a[goalId]=[b.slice(1,j),h]
  }
  const dict=new Map(),rows=[],rowFor=[]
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
     seen.add(-l);steps.push([old,l])
   }
   if(root===undefined)throw Error('noclash '+i+' '+c+' '+h)
   let out=new Set(rows[root].lits)
   for(let k=steps.length-1;k>=0;k--){
    let [r,l]=steps[k]
    if(out.has(-l)){
     out.delete(-l);for(let t of rows[r].lits)if(t!==l)out.add(t)
     root=intern([...out],0,[root,r,l])
    }
   }
   if([...out].some(x=>!c.includes(x)))throw Error('non-subset at '+i)
   rowFor[i]=root
  }
  let goal=rowFor[goalId],refs=new Int32Array(rows.length)
  refs[goal]=2
  for(let i=rows.length-1;i>=0;i--){
   let {ref,sources,lits:c}=rows[i]
   if(!refs[i])continue
   if(ref)continue
   let [a,b]=sources;refs[a]++;refs[b]++
  }

  // Pack shared subproofs as separately checked backward references.
  let books=[],where=[]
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
   if(i!==goal&&refs[i]>1&&(refs[i]-1)*cost<rows[i].lits.length+7+refs[i]&&cost<=10)refs[i]=1
   if(refs[i]&&cost>190)refs[i]=2
   costs[i]=refs[i]>1?1:cost
  }
  for(let i=0;i<=goal;i++){
   if(refs[i]<=1||rows[i].ref)continue
   let code=[]
   emit(i,code)
   const clause=rows[i].lits.map(word)
   if(books.length>=8192 || code.length>4096 || clause.length>256)throw Error('Size')
   where[i]=books.length
   books.push([pack(clause,4),pack(code,6)])
  }

  if(where[goal]!==books.length-1||rows[goal].lits.length)throw Error('Final clause')
  const next={key:[0],clauses:[]}
  for(let i=0;i<rows.length;i++)if(refs[i]&&rows[i].ref){
    const r=rows[i].ref
    next.key.push(key[r])
    next.clauses.push(clauses[r-1])
  }
  return {next,rows:books}
}

let lines=['import IMark.Research.CrossClause','','/-!',
  '# Three unavoidable pairs of mismatch flags','',
  'Each book rules out two histories in each game remaining',
  'unmerged while the corresponding pair of flags is absent.',
  'The input clauses are defined in CrossClause.', '-/','',
  'namespace IMark.Long.Cross.Checks','','open Rank.Transfer.Check','']

function write(k,rows){
  function tree(b){
    if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
    const a=tree(b.filter((_,i)=>!(i%2))),c=tree(b.filter((_,i)=>i%2))
    return '(.node '+a+'\n  '+c+')'
  }
  const n=rows.length
  const pair=String(!!(k&2))+' '+String(!!(k&1))
  lines.push('private def book'+k+' : Book :=\n  '+tree(rows)+'\n')
  lines.push('set_option maxHeartbeats 50000000 in',
    'private theorem checked'+k+' : verify wide (input '+pair+') book'+k+' 0 '+n+' = true := by decide +kernel','',
    'theorem impossible'+k+' {f : Env} (h : ∀ i, Holds f (input '+pair+' i)) : False :=',
    '  contradiction_of_book (n := '+(n-1)+') h checked'+k+' (by decide +kernel)','')
  console.log('case',k,rows.length,'rows')
}

for(let k=1;k<=3;k++){
  let job=problem(k),best
  for(let t=0;t<5;t++){
    const {next,rows}=reduce(job)
    if(!best||JSON.stringify(rows).length<JSON.stringify(best).length)best=rows
    job=next
  }
  write(k,best)
}
lines.push('end IMark.Long.Cross.Checks','')
const target='IMark/Research/CrossBook.lean'
const text=lines.join('\n')
if(process.argv.includes('--write-new'))writeFileSync(target,text,{flag:'wx'})
else if(readFileSync(target,'utf8').replaceAll('\r\n','\n')!==text)
  throw Error('Proof data differs: '+target)
