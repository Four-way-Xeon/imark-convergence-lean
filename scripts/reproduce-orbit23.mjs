// Run from the repository root with Node.js 22+ and the path to CaDiCaL.
// This script is optional. Lean checks the committed resolution books
// without executing this script, calling the solver or reading its output.
import fs from 'node:fs'
import {spawnSync} from 'node:child_process'
const solver=process.argv[2]||'cadical'
const output='IMark/Research'

// The five local rules are stated in GrowthOrbit23Clauses.lean.
// The reference row has exponents (5,5). Column 90 is the centre.
const paths=[[2],[1,2],[1,1,1],[1,1,2],[1,1,1,1,1]]

function problem(k){
  const key=[0],clauses=[]
  const atom=(r,t)=>1+144*r+t
  function emit(r,t,c,...lits){
    key.push(1+8*(144*r+t)+c)
    clauses.push(lits)
  }
  const path=paths[k],columns=k===4?[87,72]:[88,92,132]
  for(let a=1;a<=6;a++)for(let b=1;b<=5+path.length;b++){
    if(a+b>12)continue
    const r=11*a+b
    for(let t=6;t<=132;t++){
      const z=atom(r,t),s=atom(r,t-2),q=atom(r,t-3)
      const opts=[s,q]
      emit(r,t,1,-z,-s)
      emit(r,t,2,-z,-q)
      if(!(t%2)){
        const h=atom(r-11,45+t/2)
        emit(r,t,3,-z,-h)
        opts.push(h)
      }
      if(!(t%3)){
        const h=atom(r-1,60+t/3)
        emit(r,t,4,-z,-h)
        opts.push(h)
      }
      emit(r,t,0,z,...opts)
    }
  }
  let row=71
  for(const c of columns)emit(row,c,5,atom(row,c))
  for(const d of path){
    row+=1-11*d
    for(const c of columns)emit(row,c,5,atom(row,c))
  }
  emit(0,0,0,...columns.map(c=>-atom(60,c)))
  return {key,clauses}
}

function reduce({key,clauses}){
  const cnt=clauses.length
  const input='p cnf 11088 '+cnt+'\n'+clauses.map(c=>c.join(' ')+' 0\n').join('')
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

let lines=['import IMark.Research.GrowthOrbit23Clauses','','/-!',
  '# Local interpolation certificates for the second starred game','',
  'The four moving paths have dyadic step words 2, 12, 111, 112.',
  'The last certificate uses the word 11111 and two negative offsets.',
  'Each 24-bit instruction is a clause address, a backward reference',
  'or a resolution step, checked with Transfer14Check.wide.', '-/','',
  'namespace IMark.Long.GrowthOrbit23.Local','','open Rank.Transfer.Check','']

function write(k,rows){
  function tree(b){
    if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
    const a=tree(b.filter((_,i)=>!(i%2))),c=tree(b.filter((_,i)=>i%2))
    return '(.node '+a+'\n  '+c+')'
  }
  const n=rows.length
  lines.push('private def book'+k+' : Book :=\n  '+tree(rows)+'\n')
  lines.push('set_option maxHeartbeats 50000000 in',
    'private theorem checked'+k+' : verify wide (input '+k+') book'+k+' 0 '+n+' = true := by decide +kernel','',
    'theorem impossible'+k+' {f : Env} (h : ∀ i, Holds f (input '+k+' i)) : False :=',
    '  contradiction_of_book (n := '+(n-1)+') h checked'+k+' (by decide +kernel)','')
  console.log('case',k,rows.length,'rows')
}

for(let k=0;k<paths.length;k++){
  let job=problem(k),best
  for(let t=0;t<3;t++){
    const {next,rows}=reduce(job)
    if(!best||JSON.stringify(rows).length<JSON.stringify(best).length)best=rows
    job=next
  }
  write(k,best)
}
lines.push('end IMark.Long.GrowthOrbit23.Local','')
const file=output+'/GrowthOrbit23Book.lean'
const code=lines.join('\n')
if(process.argv.includes('--stdout'))process.stdout.write(code)
else{
  const saved=fs.readFileSync(file,'utf8').replaceAll('\r\n','\n')
  if(saved.trimEnd()!==code.trimEnd())throw Error('Certificate text differs')
  console.log('All orbit clauses match '+file)
}
