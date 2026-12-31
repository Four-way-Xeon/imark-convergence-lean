// Run from the repository root with Node.js 22 and Lean's CaDiCaL.
import {spawnSync} from 'node:child_process'
import {readFileSync,writeFileSync} from 'node:fs'
const solver=process.argv[2]||'cadical'
const targetFile='IMark/Research/OddMassData.lean'
const patterns=[[1,12,"****1***"],
  [1,12,"*****1*0"],
  [1,72,"**10****"],
  [1,12,"*****10*"],
  [1,72,"**1****0"],
  [1,72,"*1*****0"],
  [3,144,"***01***"],
  [3,12,"****1**1"],
  [3,72,"******10"],
  [3,72,"*****1*0"],
  [3,12,"**1*0**0"],
  [5,12,"1*******"],
  [5,12,"*****10*"],
  [5,12,"****10**"],
  [5,12,"****1**1"],
  [5,12,"****01*0"],
  [5,12,"*1*0****"],
  [5,12,"**1**010"],
  [5,12,"**10**00"],
  [5,72,"**10*1*1"],
  [5,12,"*11***00"],
  [7,12,"****1***"],
  [7,12,"*****1*0"],
  [7,36,"***1***0"],
  [7,12,"*01****0"],
  [9,12,"****1**1"],
  [9,12,"*****10*"],
  [9,12,"***01***"],
  [9,24,"**1*0**0"],
  [9,12,"****01*0"],
  [9,36,"*1*1*1*1"],
  [11,12,"1*******"],
  [11,12,"****1**1"],
  [11,12,"*1*0****"],
  [11,12,"*****100"],
  [11,144,"**1*10**"],
  [11,12,"****01*0"],
  [11,12,"****101*"],
  [11,72,"*1***1*1"],
  [11,12,"**10*0*0"],
  [11,12,"***01*0*"]]
function problem([r,L,pattern],j) {
 const q=144+r+12*j,D=3*L,n=3*q
 const names=[null],ids=new Map(),clauses=[],tags=new Map()
 function p(a,b){
  let key=a*4096+b
  if(!ids.has(key)){ids.set(key,names.length);names.push([a,b])}
  return ids.get(key)
 }
 const add=(tag,a,b,...c)=>{clauses.push(c);tags.set(c,[tag,a,b])}
 for(let d=1;d<=D;d++)if(D%d===0){
  let a=D/d
  for(let m=Math.floor((n-120)/d);m<=Math.floor((n+180)/d);m++){
    let t=p(a,m)
    if([1,3,9].includes(d)&&(d*(m+1)-n)%5===0)add(1,a,m,-t)
    if(m<=3)continue
    add(2,a,m,-t,-p(a,m-2));add(3,a,m,-t,-p(a,m-3))
    let c=[t,p(a,m-2),p(a,m-3)]
    for(let e of [2,3])if(a%e===0&&m%e===0){
     let y=p(a/e,m/e)
     add(2+e,a,m,-t,-y);c.push(y)
    }
    if(a%6===0)add(6,a,m,...c)
  }
 }
 let slot=0
 for(let i=0;i<8;i++)if(pattern[i]!=='*'){
  let t=i%4===3?p(L,q+10*(i>>2)):p(D,n+30*(i>>2)+10*(i%4))
  add(7,0,slot++,pattern[i]==='1'?t:-t)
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
    refs.push(8*(a*4096+b)+tag)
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

let total=0,hints=0,checks=0
const data=[]
for(let [i,rule] of patterns.entries()){
 const cases=[]
 for(let j=0;j<rule[1]/12;j++){
  let best,F=problem(rule,j)
  for(let n=0;n<5;n++){
    let G=trim(F)
    if(!G)throw Error('Failed pattern '+i+' case '+j)
    if(!best||best.cost>G.cost)best=G
    if(G.clauses.length===F.clauses.length)break
    F=G
  }
  let steps=encode(best)
  cases.push(steps)
  total+=steps.length;hints+=best.cost;checks++
 }
 data.push({rule,cases})
 if(process.argv.includes('--counts'))console.log(i,checks,total,hints)
}
function output(file,text){
 if(process.argv.includes('--write-new'))writeFileSync(file,text,{flag:'wx'})
 else if(readFileSync(file,'utf8').replaceAll('\r\n','\n')!==text)
   throw Error('Proof data differs: '+file)
}
const ends=[3,6,7,11,22,35,41]
let prev=0,imports=[]
for(let [idx,end] of ends.entries()){
 const name='OddMassTable'+(idx+1)
 imports.push('import IMark.Research.'+name)
 let out=['import IMark.Research.OddMassCheck\n','/-!','# Local exclusions for the weighted ternary estimate',
 '','Proof hints for forbidden patterns '+prev+' through '+(end-1)+'.','-/\n',
 'namespace IMark.Long.OddMass.Tables\n','open ResidueHits (Step)\n',
 'set_option Elab.async false','set_option maxRecDepth 65536',
 'set_option maxHeartbeats 64000000\n']
 for(let i=prev;i<end;i++){
  let {rule:[r,L,pattern],cases}=data[i]
  let terms=[]
  for(let t=0;t<8;t++)if(pattern[t]!=='*')terms.push('('+t+','+(pattern[t]==='1')+')')
  out.push('def ban'+i+' : Rule := ⟨'+[r,L/12,'['+terms.join(',')+']'].join(', ')+'⟩\n')
  out.push('private noncomputable def book'+i+' : List (List Step) := [')
  out.push(cases.map(steps=>'  ['+steps.map(([a,b])=>'('+line(a)+', '+line(b)+')').join(',\n   ')+']').join(',\n')+']\n')
  out.push('private theorem ok'+i+' : Check.check ban'+i+' book'+i+' = true := by decide +kernel\n')
  out.push('theorem valid'+i+' : Check.Valid ban'+i+' := Check.valid ok'+i+'\n')
 }
 out.push('end IMark.Long.OddMass.Tables\n')
 output('IMark/Research/'+name+'.lean',out.join('\n'))
 prev=end
}
const names=data.map((_,i)=>'ban'+i),plain=[]
for(let i=0;i<names.length;i+=8)plain.push(names.slice(i,i+8).join(','))
const out=[...imports,'','/-!','# The complete list of local exclusions','-/\n',
 'namespace IMark.Long.OddMass\n','open Tables\n',
 'def rules : List Rule := [','  '+plain.join(',\n  ')+']\n',
 'set_option maxRecDepth 4096 in',
 'theorem all_valid : ∀ R ∈ rules, Check.Valid R := by',
 '  intro R h','  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h',
 ...data.slice(0,-1).flatMap((_,i)=>['  rcases h with rfl|h','  · exact valid'+i]),
 '  subst R','  exact valid'+(data.length-1)+'\n','end IMark.Long.OddMass\n']
output(targetFile,out.join('\n'))
console.log({patterns:patterns.length,checks,steps:total,hints})
