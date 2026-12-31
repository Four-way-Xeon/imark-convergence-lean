import {readFileSync} from 'node:fs'
// Invoke with Node.js 22 or later at the repository root. The default
// mode checks exact agreement with the Lean file without writing it.
const target='IMark/Research/FourLaneData.lean'
const p=(a,b)=>a*4096+b
function model(u,x,y,z,D,cut){
 const v=5-u,I=[]
 const labels=[-1,0,x,y,-1,-1,z]
 let L=2048-(cut||2048),R=2048+(cut||2047)
 for(let d=1;d<=D;d++)if(D%d===0){
  let a=D/d
  for(let b=Math.max(0,Math.ceil(L/d));b<=Math.min(4095,Math.floor(R/d));b++){
   let t=p(a,b)
   function add(tag,...cs){I.push({code:t*8+tag,cs})}
   if(d*b%5===labels[d])add(1,t)
   if(b<=v)continue
   add(2,-t,-(t-u))
   add(3,-t,-(t-v))
   let c=[t,t-u,t-v]
   for(let q of [2,3])if(a%q===0&&b%q===0){
    let h=p(a/q,b/q)
    add(2+q,-t,-h)
    c.push(h)
   }
   if(a%6===0)add(6,...c)
  }
 }
 let link=new Map()
 for(let i=0;i<I.length;i++)for(let t of I[i].cs){
  if(!link.has(t))link.set(t,[])
  link.get(t).push(i)
 }
 return {I,link}
}
function propagate(M,assume=[],parent=null){
 const {I,link}=M
 let values=parent?new Map(parent.values):new Map()
 let queue=[], conflict=null
 function inspect(i){
   let {code,cs}=I[i]
   let unknown=0
   for(let t of cs){
    if(values.has(t))return
    if(!values.has(-t)){
     if(unknown)return
     unknown=t
    }
   }
   if(!unknown){conflict=i;return}
   values.set(unknown,i)
   queue.push(unknown)
 }
 for(let a of assume)if(!values.has(a)){
  if(values.has(-a))return {values,conflict:values.get(-a),assume}
  values.set(a,-1);queue.push(a)
 }
 if(!parent)for(let i=0;i<I.length;i++)if(I[i].cs.length===1)inspect(i)
 for(let k=0;k<queue.length&&conflict===null;k++){
  for(let i of link.get(-queue[k])||[]){
   inspect(i)
   if(conflict!==null)break
  }
 }
 return {values,conflict,assume}
}
function explain(M,Q,except=[]){
 const {I}=M,{values,conflict}=Q
 let used=new Set(),out=[]
 function visit(i){
  if(i<0||i===undefined||used.has(i))return
  used.add(i)
  for(let t of I[i].cs)if(!except.includes(-t))visit(values.get(-t))
  out.push(I[i].code)
 }
 visit(conflict)
 return out
}
function bisect(M,R,h,t,D){
 for(let span of [36,120,300,600,1000,2000])for(let d=1;d<=D;d++)if(D%d===0){
  for(let m=Math.ceil((t-span)/d);m<=Math.floor((t+span)/d);m++){
   if(m<1)continue
   let v=p(D/d,m)
   if(R.values.has(v)||R.values.has(-v))continue
   let A=propagate(M,[v],R);if(A.conflict===null)continue
   let B=propagate(M,[-v],R);if(B.conflict===null)continue
   return [v,explain(M,A,[h,v]),explain(M,B,[h,-v])]
  }
 }
}
function run(u,x,y,z){
 let f=u===1&&x===4&&y===1&&z===0?2:
   ((x===2*u&&y===5-2*u||y===2*u&&x===5-2*u)&&(z===u||z===5-u))?6:0
 let D=f===2?72:f===6?216:648
 let M=model(u,x,y,z,D,0)
 let Q=propagate(M)
 let proofs=[]
 if(!f){
  if(Q.conflict===null)return {bad:[['direct']]}
  proofs.push([0,0,explain(M,Q)])
  return {bad:[],proofs,f}
 }
 let bad=[]
 for(let d of [2*f,3*f])for(let t=1440;t<1440+5*D;t++)if(t%d===0&&t%5===(f===6?0:1)){
  let h=p(D/d,t/d)
  let R=propagate(M,[h],Q)
  if(R.conflict===null){
   let extra=bisect(M,R,h,t,D)
   if(extra){
    proofs.push([d,t,extra[1],extra[2],extra[0]])
    continue
   }
   bad.push([d,t]);continue
  }
  let proof=explain(M,R,[h])
  proofs.push([d,t,proof])
 }
 const H=new Map(M.I.map(row=>[row.code,row.cs]))
 for(let [d,t,A,B,v] of proofs){
  for(let [list,choice] of B?[[A,v],[B,-v]]:[[A,0]]){
   let blocked=new Set([-p(D/d,t/d),-choice]),found=false
   for(let ref of list){
    let unknown=H.get(ref).filter(q=>!blocked.has(q))
    if(unknown.length>1)throw Error('Inference is not forced')
    if(unknown.length===0){found=true;break}
    blocked.add(-unknown[0])
   }
   if(!found)throw Error('Missing contradiction')
  }
 }
 return {bad,proofs,f}
}
let count=0,total=0,entries=[]
for(let u of [1,2])for(let x of [1,2,3,4])for(let y of [1,2,3,4])for(let z=0;z<5;z++){
 let side=a=>a===u||a===2*u
 if(side(x)===side(y))continue
 let {bad,proofs,f}=run(u,x,y,z)
 if(bad.length)throw Error('Unsupported pattern '+[u,x,y,z,JSON.stringify(bad)])
 if(proofs){
  let size=proofs.reduce((a,b)=>a+b[2].length+(b[3]||[]).length,0)
  total+=size;count+=proofs.length
  entries.push({u,x,y,z,f,proofs})
 }
}
function arr(xs){
 let lines=[]
 for(let i=0;i<xs.length;i+=9)lines.push(xs.slice(i,i+9).join(','))
 return '['+lines.join(',\n          ')+']'
}
function block(f,[d,t,A,B,cut],i){
 if(!f)return '[([],'+arr(A)+')]'
 const q=f*(i<18?2:3)
 const at=(f===6?1440:i<18?1456:1446)+q*5*(i<18?i:i-18)
 if(d!==q||t!==at)throw Error('Slot mismatch '+[f,d,t,i,q,at])
 if(!B)return '[([],'+arr([7,...A])+')]'
 let lit=2*((cut>>12)*1e7+cut%4096)+1
 return '[(['+lit+'],'+arr([7,...A])+'),\n       ([],'+arr([7,0,...B])+')]'
}
let out=[
'import IMark.Research.FourLaneCheck\n',
'/-!',
'# Four-row implications',
'',
'A direct contradiction uses one proof. The other tables test 18',
'possible halves and 12 possible thirds. Four entries split on a',
'single literal. All inferences are replayed by UnitProof.',
'-/\n',
'namespace IMark.Long.FourLane\n',
'open LaneGrid (Opposite)\nopen ResidueHits (Step)\n',
'set_option Elab.async false',
'set_option maxRecDepth 65536',
'set_option maxHeartbeats 50000000\n',
'private def book (u x y z : Nat) : List (List Step) :=',
'  match u,x,y,z with'
]
for(let {u,x,y,z,f,proofs} of entries){
 out.push('  | '+[u,x,y,z].join(',')+' => [')
 out.push('      '+proofs.map((p,i)=>block(f,p,i)).join(',\n      ')+']')
}
out.push('  | _,_,_,_ => []\n',`
private def run (s : LaneGrid.Check.Spec) : Bool :=
  let table := book s.u s.x s.y s.z
  (List.range (if mode s = 0 then 1 else 30)).all fun i =>
    test s i (table[i]?.getD [])

private theorem checked14 : ∀ x y z : Fin 5,
    Opposite 1 x y → run ⟨1,4,x,y,z⟩ = true := by
  unfold Opposite
  decide +kernel

private theorem checked23 : ∀ x y z : Fin 5,
    Opposite 2 x y → run ⟨2,3,x,y,z⟩ = true := by
  unfold Opposite
  decide +kernel

theorem verified {s : LaneGrid.Check.Spec} (g : Rank.Star s.u s.v)
    (sides : Opposite s.u s.x s.y) (hz : s.z < 5) {i : Nat}
    (hi : i < if mode s = 0 then 1 else 30) :
    ∃ hints, test s i hints = true := by
  have ok : run s = true := by
    rcases s with ⟨u,v,x,y,z⟩
    change Rank.Star u v at g
    change Opposite u x y at sides
    have h : x < 5 ∧ y < 5 := by
      unfold Rank.Star at g
      unfold Opposite at sides
      omega
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact checked14 ⟨x,h.1⟩ ⟨y,h.2⟩ ⟨z,hz⟩ sides
    exact checked23 ⟨x,h.1⟩ ⟨y,h.2⟩ ⟨z,hz⟩ sides
  unfold run at ok
  exact ⟨_,List.all_eq_true.mp ok i (List.mem_range.mpr hi)⟩

end IMark.Long.FourLane`.trimEnd()+'\n')
let source=out.join('\n')
if(process.argv.includes('--stdout'))process.stdout.write(source)
else if(process.argv.includes('--counts'))console.log({count,total,length:source.length})
else{
 if(readFileSync(target,'utf8').replaceAll('\r\n','\n')!==source)
  throw Error('Four-row data differs')
 console.log('Matched',count,'proofs with',total,'game-rule and lane hints.')
}
