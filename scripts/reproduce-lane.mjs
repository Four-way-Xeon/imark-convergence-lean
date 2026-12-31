// Run with Node.js 22 or later from the repository root.
import {readFileSync} from 'node:fs'
const D=216
const target='IMark/Research/LaneData.lean'
function proof(u,x,y,z,M){
 const v=5-u
 const I=[],Q=[],lit=(a,b)=>4096*a+b
 for(let d=1;d<=D;d++)if(D%d===0){
  let a=D/d
  for(let b=0;b<=Math.floor(M/d);b++){
   let t=lit(a,b)
   function add(tag,...cs){I.push({code:t*8+tag,cs})}
   if(d===1&&b%5===0||d===2&&2*b%5===x||d===3&&3*b%5===y)add(1,t)
   if(d===1&&b%5===z)add(1,-t)
   if(b<=v)continue
   add(2,-t,-(t-u))
   add(3,-t,-(t-v))
   let c=[t,t-u,t-v]
   for(let q of [2,3])if(a%q===0&&b%q===0){
     let p=lit(a/q,b/q)
     add(2+q,-t,-p)
     c.push(p)
   }
   if(a%6===0)add(6,...c)
  }
 }
 let val=new Map(),changed=true
 while(changed){
  changed=false
  let best=null
  for(let {code,cs} of I){
   if(cs.some(t=>val.has(t)))continue
   let unknown=cs.filter(t=>!val.has(-t))
   if(unknown.length>1)continue
   let hints=new Set()
   for(let t of cs)if(val.has(-t))for(let h of val.get(-t))hints.add(h)
   hints.add(code)
   if(!unknown.length){
    if(!best||hints.size<best.size)best=hints
    continue
   }
   val.set(unknown[0],hints)
   changed=true
  }
  if(best)return [...best]
 }
 return null
}
let data=[],all=0,dmax=0
for(let u of [1,2])for(let x of [1,2,3,4])for(let y of [1,2,3,4])for(let z of [2*u,5-2*u]){
 let side=t=>t===u||t===2*u
 if(side(x)===side(y))continue
 let out
 for(let radius of [36,60,96,120,180,240,360,480,720,1000,1200,1440]){
  out=proof(u,x,y,z,radius)
  if(out){dmax=Math.max(dmax,radius);break}
 }
 if(!out)throw Error('Missing proof '+[u,x,y,z])
 data.push({u,x,y,z,out})
 all+=out.length
}
if(process.argv.includes('--counts')){
 console.log(data.map(({u,x,y,z,out})=>[u,x,y,z,out.length,Math.max(...out.map(h=>(h>>3)%4096*D/((h>>3)>>12)))]))
 console.log({all,dmax});process.exit(0)
}
function wrap(xs){
 let parts=[]
 for(let i=0;i<xs.length;i+=8)parts.push(xs.slice(i,i+8).join(','))
 return '['+parts.join(',\n      ')+']'
}
const source=[
'import IMark.Research.LaneCheck\n',
'/-!',
'# Short proofs for the two possible extra residues',
'',
'Each line starts from three complete progressions and one missing',
'residue. All 32 contradictions use only unit propagation.',
'-/\n',
'namespace IMark.Long.LaneGrid.Check\n',
'set_option maxRecDepth 65536',
'set_option maxHeartbeats 8000000\n',
'private def hints (u x y z : Nat) : List Nat :=',
'  match u,x,y,z with',
...data.map(({u,x,y,z,out})=>'  | '+[u,x,y,z].join(',')+' => '+wrap(out)),
'  | _,_,_,_ => []\n',
'private theorem table14 : ∀ x y z : Fin 5, Valid ⟨1,4,x,y,z⟩ →',
'    check ⟨1,4,x,y,z⟩ (hints 1 x y z) = true := by decide +kernel\n',
'private theorem table23 : ∀ x y z : Fin 5, Valid ⟨2,3,x,y,z⟩ →',
'    check ⟨2,3,x,y,z⟩ (hints 2 x y z) = true := by decide +kernel\n',
'theorem verified {u v x y z : Nat} (g : Rank.Star u v) (h : Valid ⟨u,v,x,y,z⟩) :',
'    ∃ p, check ⟨u,v,x,y,z⟩ p = true := by',
'  have hs : x < 5 ∧ y < 5 ∧ z < 5 := by',
'    simp only [Valid,Opposite] at h',
'    unfold Rank.Star at g',
'    omega',
'  refine ⟨hints u x y z,?_⟩',
'  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩',
'  · exact table14 ⟨x,hs.1⟩ ⟨y,hs.2.1⟩ ⟨z,hs.2.2⟩ h',
'  exact table23 ⟨x,hs.1⟩ ⟨y,hs.2.1⟩ ⟨z,hs.2.2⟩ h\n',
'end IMark.Long.LaneGrid.Check\n'
].join('\n')
if(process.argv.includes('--stdout'))process.stdout.write(source)
else{
 if(readFileSync(target,'utf8').replaceAll('\r\n','\n')!==source)
  throw Error('Proof data differs')
 console.log('Matched all',data.length,'certificates with',all,'unit propagation hints.')
}
