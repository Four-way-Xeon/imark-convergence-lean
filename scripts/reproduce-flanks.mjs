// From the repository root, run under Node.js 22 or later. No solver required.
import {readFileSync} from 'node:fs'
const target='IMark/Research/FlankData.lean'
const p=(a,b)=>a*4096+b
function model(u,D,n,w,x,y){
 const v=5-u,I=[]
 let L=n?n-100:0,R=n?n+100:4095
 for(let d=1;d<=D;d++)if(D%d===0){
  let a=D/d
  for(let b=Math.max(0,Math.ceil(L/d));b<=Math.min(4095,Math.floor(R/d));b++){
   let t=p(a,b)
   function add(tag,...cs){I.push({code:t*8+tag,cs})}
   if(n===0&&d*b%5===[-1,0,x,y][d])add(1,t)
   if(n&&d===1&&Math.abs(b-n)<=w&&(u===1?[2,3]:[1,4]).includes((b-n+500)%5))add(1,-t)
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

function close(M,Q,D){
 let learned=[]
 while(Q.conflict===null&&learned.length<180){
  let picked=false
  outer:for(let d=1;d<=D;d++)if(D%d===0)for(let m=1;m<4095/d;m++){
   let v=p(D/d,m)
   if(Q.values.has(v)||Q.values.has(-v))continue
   for(let t of [v,-v]){
    let U=propagate(M,[t],Q)
    if(U.conflict===null)continue
    let A=explain(M,U,[t])
    let code=-(1+learned.length)
    learned.push([-t,A])
    let pos=M.I.length
    M.I.push({code,cs:[-t]})
    if(!M.link.has(-t))M.link.set(-t,[])
    M.link.get(-t).push(pos)
    Q=propagate(M)
    picked=true
    break outer
   }
  }
  if(!picked)return null
 }
 if(Q.conflict===null)return null
 learned.push([null,explain(M,Q)])
 let need=new Set([learned.length-1]),pick=[]
 for(let i=learned.length-1;i>=0;i--){
  if(!need.has(i))continue
  let [literal,A]=learned[i]
  pick.unshift(i)
  for(let code of A)if(code<0)need.add(-1-code)
 }
 return pick.map((i,j)=>[learned[i][0],learned[i][1].map(code=>code>=0?code:8*(j-pick.indexOf(-1-code)-1))])
}

const rows=[]
for(let [u,d,D] of [[2,1,6],[2,2,12],[2,3,18],[1,1,6],[1,3,18]]){
 for(let i=0;i<6;i++){
  let n=108+i*d,h=p(D/d,n/d),w=d===1?7:u===1?58:31
  let M=model(u,D,n,w),Q=propagate(M,[h]),steps
  if(Q.conflict!==null)steps=[[null,[7,...explain(M,Q,[h])]]]
  else{
   let [v,A,B]=bisect(M,Q,h,n,D)
   steps=[[-v,[7,...A]],[null,[7,0,...B]]]
  }
  rows.push({u,d,i,x:0,y:0,steps})
 }
}
for(let [x,y] of [[1,2],[2,1],[3,2],[2,3],[4,3],[3,4]]){
 let M=model(2,648,0,0,x,y),Q=propagate(M),steps=close(M,Q,648)
 if(!steps)throw Error('Insufficient clauses')
 rows.push({u:2,d:0,i:0,x,y,steps})
}
function arr(xs){
 let lines=[]
 for(let i=0;i<xs.length;i+=9)lines.push(xs.slice(i,i+9).join(','))
 return '['+lines.join(',\n          ')+']'
}
function step([literal,hints]){
 let code=Math.abs(literal),atom=2*((code>>12)*1e7+code%4096)+(literal<0?1:0)
 return '('+(literal===null?'[]':'['+atom+']')+','+arr(hints)+')'
}
let out=[
'import IMark.Research.FlankCheck\n',
'/-!',
'# Finite local tests and the six remaining configurations',
'',
'The first thirty tables use one fixed division and one residue',
'modulo six of its quotient. The last six tables rule out three',
'complete progressions with the specified projected offsets.',
'-/\n',
'namespace IMark.Long.FlankGap\n',
'open ResidueHits (Step)\n',
'set_option maxRecDepth 65536',
'set_option maxHeartbeats 8000000\n',
'private def proof (u d i x y : Nat) : List Step :=',
'  match u,d,i,x,y with'
]
for(let {u,d,i,x,y,steps} of rows){
 out.push('  | '+[u,d,i,x,y].join(',')+' => [')
 out.push('      '+steps.map(step).join(',\n      ')+']')
}
out.push('  | _,_,_,_,_ => []\n',`
private theorem localTable : ∀ i : Fin 6,
    test ⟨1,4,0,0,0⟩ 1 i (proof 1 1 i 0 0) = true ∧
    test ⟨1,4,0,0,0⟩ 3 i (proof 1 3 i 0 0) = true ∧
    test ⟨2,3,0,0,0⟩ 1 i (proof 2 1 i 0 0) = true ∧
    test ⟨2,3,0,0,0⟩ 2 i (proof 2 2 i 0 0) = true ∧
    test ⟨2,3,0,0,0⟩ 3 i (proof 2 3 i 0 0) = true := by decide +kernel

theorem local_verified {u v d i : Nat} (g : Rank.Star u v) (hi : i < 6)
    (hd : d = 1 ∨ d = 3 ∨ (u = 2 ∧ d = 2)) :
    ∃ hints, test ⟨u,v,0,0,0⟩ d i hints = true := by
  obtain ⟨a,b,c,e,f⟩ := localTable ⟨i,hi⟩
  refine ⟨proof u d i 0 0,?_⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases hd with rfl|rfl|h
    · exact a
    · exact b
    omega
  rcases hd with rfl|rfl|⟨_,rfl⟩
  · exact c
  · exact f
  exact e

private theorem tripleTable : ∀ x y : Fin 5,
    LaneGrid.Opposite 2 x y → ¬ Tracks.flank 2 x y →
    test ⟨2,3,x,y,0⟩ 0 0 (proof 2 0 0 x y) = true := by
  unfold LaneGrid.Opposite Tracks.flank
  decide +kernel

theorem triple_verified {x y : Nat} (h : LaneGrid.Opposite 2 x y)
    (hf : ¬ Tracks.flank 2 x y) :
    ∃ hints, test ⟨2,3,x,y,0⟩ 0 0 hints = true := by
  have h₀ : x < 5 ∧ y < 5 := by unfold LaneGrid.Opposite at h; omega
  exact ⟨_,tripleTable ⟨x,h₀.1⟩ ⟨y,h₀.2⟩ h hf⟩

end IMark.Long.FlankGap`.trimEnd()+'\n')
let source=out.join('\n')
if(process.argv.includes('--stdout'))process.stdout.write(source)
else if(process.argv.includes('--counts'))console.log({length:source.length,proofs:rows.length})
else{
 if(readFileSync(target,'utf8').replaceAll('\r\n','\n')!==source)
  throw Error('Flank data differs')
 console.log('Matched',rows.length,'proofs in',target)
}
