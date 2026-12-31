// Run from the repository root with Node.js 22+ and the path to CaDiCaL.
// This script is optional. Lean checks the committed resolution books
// without executing this script, calling the solver or reading its output.
import fs from 'node:fs'
import {spawnSync} from 'node:child_process'
const solver=process.argv[2]||'cadical'
const output=process.argv[3]

function problem(u){
  const v=5-u,W=u===1?36:49
  const key=[0],clauses=[],used=new Set()
  const C=(d,i,z)=>217+3*(108*d+i)+z
  const P=(d,a)=>1+5*d+a
  const Q=q=>181+q
  function emit(d,i,j,...lits){
    key.push(1+8192*d+64*i+j)
    clauses.push(lits)
  }
  // Each row follows one scale. Its head records the residues of
  // the base so that a division uses the correct follower row.
  for(let a=3-u;a<=5;a++)for(let b=3-u;b<=5;b++){
    const d=6*a+b
    emit(d,108,0,P(d,0),P(d,1))
    emit(d,108,1,P(d,2),P(d,3),P(d,4))
    emit(d,108,2,-P(d,0),-P(d,1))
    for(let r=0;r<3;r++)emit(d,108,3+r,-P(d,2+r),-P(d,2+(r+1)%3))
    for(let h=0;h<2;h++)for(let t=0;t<3;t++){
      emit(d,108,6+3*h+t,-P(d,h),-P(d,2+t),P(d-6,2+(2*t+h)%3))
      emit(d,108,12+3*h+t,-P(d,h),-P(d,2+t),P(d-1,(t+h)%2))
    }
    if(a>3&&b>=3)emit(d,108,18,P(d,0))
    if(a>=3&&b>3)emit(d,108,19,P(d,2))
    for(let i=54-W;i<=54+W;i++){
      const ch=[[d,i-u],[d,i-v]],low=[0,1,2].map(z=>C(d,i,z))
      for(let [r,j] of [[d,i],...ch])used.add(108*r+j)
      if(i%6)emit(d,i,3,...low)
      else for(let k=0;k<2;k++)emit(d,i,4+k,...low,C(...ch[k],0))
      for(let z=0;z<3;z++)for(let k=0;k<2;k++)
        emit(d,i,6+2*z+k,-C(d,i,z),-C(...ch[k],z))
      for(let k=0;k<5;k++){
        if(k<2?i%2:i%3)continue
        const dest=k<2?[d-6,27+i/2+3*k]:[d-1,36+i/3+2*(k-2)]
        used.add(108*dest[0]+dest[1])
        for(let z=0;z<3;z++)emit(d,i,12+5*z+k,-P(d,k),-C(d,i,z),-C(...dest,z))
      }
      for(let h=0;h<(i%2?1:2);h++)for(let t=0;t<(i%3?1:3);t++){
        const tests=[],opts=ch.slice()
        if(!(i%2)){tests.push(-P(d,h));opts.push([d-6,27+i/2+3*h])}
        if(!(i%3)){tests.push(-P(d,t+2));opts.push([d-1,36+i/3+2*t])}
        if(!(i%6))for(let z=0;z<3;z++)
          emit(d,i,45+6*z+3*h+t,...tests,...low,...opts.map(p=>C(...p,z)))
        for(let [k,[z,y]] of [[1,0],[2,0],[2,1]].entries())
          emit(d,i,27+6*k+3*h+t,...tests,-C(d,i,z),...opts.map(p=>C(...p,y)))
      }
    }
  }
  for(let p of [...used].sort((a,b)=>a-b)){
    const d=Math.floor(p/108),i=p%108
    for(let z=0;z<3;z++)emit(d,i,z,-C(d,i,z),-C(d,i,(z+1)%3))
  }
  // A window of length five containing at most one zero.
  for(let q=0;q<36;q++)for(let j=0;j<5;j++)for(let i=j+1;i<5;i++)
    emit(36,q,5*i+j,-Q(q),-C(28,36+q+i,0),-C(28,36+q+j,0))
  emit(36,36,0,...Array.from({length:36},(_,q)=>Q(q)))
  if(new Set(key).size!==key.length)throw Error('Duplicate input key')
  return {key,clauses}
}

function reduce({key,clauses}){
  const cnt=clauses.length
  const input='p cnf 11880 '+cnt+'\n'+clauses.map(c=>c.join(' ')+' 0\n').join('')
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
  let books=[],where=[],inputs=[0],index=new Map()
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
   if(ref){let k=key[ref];if(!index.has(k)){index.set(k,inputs.length);inputs.push(k)}s.push(index.get(k));return}
   if(where[k]!==undefined){s.push(0x8000+where[k]);return}
   let [x,y,l]=sources
   emit(x,s);emit(y,s);s.push(0xa000+word(l))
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
   books.push([pack(clause,4),pack(code,4)])
  }

  if(where[goal]!==books.length-1||rows[goal].lits.length)throw Error('Final clause')
  const next={key:[0],clauses:[]}
  for(let i=0;i<rows.length;i++)if(refs[i]&&rows[i].ref){
    const r=rows[i].ref
    next.key.push(key[r])
    next.clauses.push(clauses[r-1])
  }
  return {next,rows:books,map:inputs}
}

function writeBook(u,{rows,map}){
  const suffix=u===1?'14':'23',dict=[]
  for(let j=0;j<map.length;j+=64){
   const part=map.slice(j,j+64)
   const keys='0x'+part.reverse().map(x=>x.toString(16).padStart(5,'0')).join('')
   dict.push([keys,'0'])
  }
  const stop=rows.length
  const work=1800
  const lines=[
   'import IMark.Research.GrowthRoughClauses','','/-!',
   '# Resolution certificate for arbitrary five-heap windows','',
   'The input dictionary names '+(map.length-1)+' clauses using 20-bit indices.',
   'The proof has '+rows.length+' rows. Each row stores its claimed clause and',
   'its derivation as 16-bit words, least significant first. Words below',
   '8000 (hexadecimal) index the dictionary, 8000 through 9FFF reference',
   'prior rows and A000 through FFFF are resolution instructions.','',
   'Every instruction is checked in the kernel using Transfer14Check.',
   'GrowthRoughClauses defines all available input clauses.', '-/','',
   'namespace IMark.Long.GrowthRough.Game'+suffix+'','', 'open Rank.Transfer.Check',''
  ]
  let k=0
  function tree(b,n=0){
   if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
   let a=tree(b.filter((_,i)=>!(i%2)),n+1)
   let c=tree(b.filter((_,i)=>i%2),n+1)
   let r='(.node '+a+'\n  '+c+')'
   if(n===7&&r.length>1000){let x='page'+(k++);lines.push('private def '+x+' : Book :=\n  '+r+'\n');return x}
   return r
  }
  lines.push('private def keys : Book :=\n  '+tree(dict)+'\n')
  lines.push('private def book : Book :=\n  '+tree(rows)+'\n')
  let chunks=[],p=0
  while(p<stop){
   let q=p,s=0
   while(q<stop&&s<work){s+=(rows[q][1].length-2)/4;q++}
   let nm='part'+chunks.length
   lines.push('set_option maxHeartbeats 10000000 in\nprivate theorem '+nm+' : verify coding (readInput '+u+' keys) book '+p+' '+(q-p)+' = true := by decide +kernel')
   chunks.push({p,q,nm});p=q
  }
  function glue(c){
   if(c.length===1)return c[0].nm
   let n=Math.floor(c.length/2)
   let a=glue(c.slice(0,n)),b=glue(c.slice(n))
   return '(join (p := '+c[0].p+') (q := '+(c[n].p-c[0].p)+') (r := '+(c.at(-1).q-c[n].p)+') '+a+'\n    '+b+')'
  }
  lines.push('','private theorem checked : verify coding (readInput '+u+' keys) book 0 '+stop+' = true :=\n  '+glue(chunks))
  lines.push('', 'theorem impossible {f : Env} (h : ∀ i, Holds f (input '+u+' i)) : False :=',
   '  contradiction_of_book (input := readInput '+u+' keys) (f := f) (n := '+(stop-1)+')',
   '    (fun _ => h _) checked (by decide +kernel)')
  lines.push('','end IMark.Long.GrowthRough.Game'+suffix+'','')
  const file=(output||'IMark/Research')+'/GrowthRoughBook'+suffix+'.lean'
  const source=lines.join('\n')
  if (output) fs.writeFileSync(file,source)
  else if (source.trimEnd()!==fs.readFileSync(file,'utf8').replaceAll('\r\n','\n').trimEnd())
    throw Error('Certificate text differs for '+file)
  console.log(output?'Wrote':'Verified',file,{stop,work,parts:chunks.length})
}

for(let u of [1,2]){
  let job=problem(u)
  for(let i=0;i<(u===1?3:2);i++)job=reduce(job).next
  writeBook(u,reduce(job))
}
