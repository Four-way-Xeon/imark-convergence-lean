// Run from the repository root with Node.js 22 or later.
// Supply Lean's CaDiCaL executable as the first argument.
// By default this checks the committed data without writing files.
// Add --stdout to print the regenerated Lean module.
import {spawnSync} from 'node:child_process'
import {readFileSync} from 'node:fs'
const solver=process.argv[2] || 'cadical'
const targetFile='IMark/Research/PhaseConfinementData.lean'

// Each atom says that a*k+b has value zero. The block start is
// 30 times its slope. Every start is in the scope of a common
// eventual threshold once k passes that threshold.
function problem(u,k,mode,cap,D,W){
 const names=[null],ids=new Map(),clauses=[],tags=new Map()
 function p(a,b){
   let key=a*1e6+b
   if(!ids.has(key)){ids.set(key,names.length);names.push([a,b])}
   return ids.get(key)
 }
 const add=(id,a,b,...c)=>{clauses.push(c);tags.set(c,[id,a,b])}
 const x=5*D,target=mode===0?k:0
 add(1,0,0,...Array.from({length:D},(_,i)=>p(x,30*x+5*i+target)))
 const A=[]
 for(let a=5;a<=cap*5;a*=2)for(let b=a;b<=cap*5;b*=3)A.push(b)
 for(let a of A.sort((a,b)=>b-a))for(let b=30*a-W;b<31*a+W;b++){
   let t=p(a,b)
   if(!mode&&(b%5===k||b%5===(k+3-u)%5))add(2,a,b,-t,-p(a,b-(3-u)))
   if(mode&&b%5===k)add(2,a,b,-t)
   add(3,a,b,-t,-p(a,b-u))
   add(4,a,b,-t,-p(a,b-5+u))
   const c=[t,p(a,b-u),p(a,b-5+u)]
   for(let d of [2,3])if(a%d===0&&b%d===0){
    let z=p(a/d,b/d)
    c.push(z)
    add(d+3,a,b,-t,-z)
   }
   if(a%6===0)add(7,a,b,...c)
 }
 return {names,clauses,tags}
}

function trim({names,clauses,tags}){
 const input='p cnf '+(names.length-1)+' '+clauses.length+'\n'+clauses.map(x=>x.join(' ')+' 0\n').join('')
 const run=spawnSync(solver,['-q','--no-binary','--lrat','-','-'],{input,encoding:'utf8',maxBuffer:1e8,windowsHide:true})
 if(run.status===10)return null
 if(run.status!==20)throw Error('solver '+run.status+' '+run.error)
 const rows=run.stdout.split('\n').filter(x=>/^\d+ -?\d/.test(x)).map(x=>x.trim().split(/\s+/).map(Number))
 let need=new Set([rows.at(-1)[0]]),proof=[],cost=0
 for(let row of rows.reverse()){
  let id=row[0]
  if(!need.delete(id))continue
  const end=row.indexOf(0),deps=row.slice(end+1,row.lastIndexOf(0))
  if(deps.some(x=>x<=0||x>=id))throw Error('lrat')
  for(let x of deps)need.add(x)
  proof.push({id,deps,c:row.slice(1,end)})
  cost+=deps.length
 }
 const orig=new Map([...need].map(i=>[i,clauses[i-1]]))
 return {names,clauses:[...orig.values()],tags,orig,proof:proof.reverse(),cost}
}

function encode({names,tags,orig,proof}){
 let hist=new Map(),rows=[]
 const lit=x=>{let [a,b]=names[Math.abs(x)];return 2*(a*10000000+b)+(x<0?1:0)}
 for(let {id,c,deps} of proof){
  let block=new Set(c),refs=[],found=false
  for(let ref of deps){
   let d=orig.get(ref),unknown=d.filter(x=>!block.has(x))
   if(unknown.length>1)throw Error('non-unit')
   let pos=hist.get(ref)
   if(pos!==undefined)refs.push(8*(hist.size-pos-1))
   else{
    let [tag,a,b]=tags.get(d)
    refs.push(8*(a*10000000+b)+tag)
   }
   if(!unknown.length){found=true;break}
   block.add(-unknown[0])
  }
  if(!found)throw Error('no conflict')
  hist.set(id,hist.size);orig.set(id,c)
  rows.push([c.map(lit),refs])
 }
 if(rows.at(-1)[0].length)throw Error('not done')
 return rows
}


function line(xs) {
 let ans=[],part=''
 for(let i=0;i<xs.length;i++){
  part+=xs[i]+(i===xs.length-1?'':',')
  if(part.length>=84){ans.push(part);part=''}
 }
 if(part)ans.push(part)
 return '['+ans.join('\n      ')+']'
}
const lines=[]
lines.push('import IMark.Research.PhaseConfinementCheck\n',
'/-!','# Fourteen checked residue implications','',
'The first ten checks remove isolated zeros on an avoided residue.',
'The final four checks rule out sufficiently large losing multiples',
'of five if the indicated single residue is absent. The suffix of each',
'name records the smaller subtraction and the residue.','-/\n',
'namespace IMark.Long.PhaseConfinement\n','open ResidueHits (Step)\n',
'set_option Elab.async false','set_option maxRecDepth 65536\n')

const selections=[[48,12,35,0,1,0],
  [72,36,28,0,1,1],
  [144,6,46,0,1,2],
  [48,12,35,0,1,3],
  [72,72,35,0,1,4],
  [48,12,35,0,2,0],
  [72,24,35,0,2,1],
  [216,12,52,0,2,2],
  [48,12,35,0,2,3],
  [36,6,38,0,2,4],
  [432,6,48,1,1,2],
  [648,18,65,1,1,3],
  [432,6,48,1,2,1],
  [432,6,48,1,2,4]]
let total=0
for(const [cap,D,W,mode,u,k] of selections){
  let F=problem(u,k,mode,cap,D,W),best
  for(let i=0;i<6;i++){
    let G=trim(F)
    if(!G)throw Error('Expected an inconsistent set of clauses')
    if(!best||best.cost>G.cost)best=G
    if(G.clauses.length===F.clauses.length)break
    F=G
  }
  let steps=encode(best)
  total+=steps.length
  let name=(mode?'single':'pairs')+u+k
 lines.push('private def '+name+'Spec : Check.Spec := ⟨'+[u,5-u,k,D,!!mode].join(', ' )+'⟩\n')
 lines.push('private noncomputable def '+name+'Data : List Step := [')
 lines.push(steps.map(([a,b])=>'  ('+line(a)+',\n    '+line(b)+')').join(',\n')+']\n')
 lines.push('set_option maxHeartbeats 32000000 in')
 lines.push('private theorem '+name+'Ok : Check.check '+name+'Spec '+name+'Data = true := by')
 lines.push('  decide +kernel\n')
 lines.push('theorem '+name+' : '+(mode?'Missing':'Avoid')+' '+u+' '+(5-u)+' '+k+' → Missing '+u+' '+(5-u)+' '+(mode?0:k)+' :=')
 lines.push('  Check.sound (s := '+name+'Spec) (by decide) (by decide) (by decide) '+name+'Ok\n')
}
lines.push('end IMark.Long.PhaseConfinement\n')
const source=lines.join('\n')
if(process.argv.includes('--stdout'))process.stdout.write(source)
else{
  if(readFileSync(targetFile,'utf8').replaceAll('\r\n','\n')!==source)
    throw Error('Proof hints differ. Rebuild with the matching solver version.')
  console.log('Matched all',selections.length,'certificates with',total,'checked propagation steps.')
}
