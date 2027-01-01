// Node.js 22+ with the path to CaDiCaL as the first argument.
// By default, verify the checked-in certificate text without writing files.
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const solver=process.argv[2]||'cadical'
// Each interval is [coefficient, first offset, last offset].
// Their only purpose is to keep the search space small.
const schemes={"1":[[1,2,3,4,6,8,9,12,18,24,27,36,54,72],[[30,-13,-1],[60,-13,4],[80,-2,2],[90,-15,2],[120,-13,17],[135,-11,2],[180,-19,17],[240,-13,25],[270,-27,8],[360,-43,38],[405,-11,-7],[540,-49,17],[720,-43,77],[810,-27,-11],[1080,-43,38],[1620,-49,-13],[2160,-43,77]]],"2":[[2,3,4,6,8,12,16,18,24,27,32,36,48,54,72,81,96,108,144,162,216,243,288,324,432,486,648,864,972,1296,1944,2592,3888,7776],[[10,-1,-1],[20,-2,-2],[30,-6,-3],[40,-1,-1],[45,-1,-1],[60,-13,1],[80,-2,-2],[90,-16,0],[120,-16,5],[135,-3,-1],[160,0,5],[180,-21,5],[240,-13,10],[270,-9,1],[320,10,10],[360,-22,17],[405,-5,-1],[480,-16,19],[540,-16,5],[720,-43,31],[810,-18,7],[960,-16,47],[1080,-33,17],[1215,-12,-12],[1440,-38,67],[1620,-46,17],[2160,-76,39],[2430,-27,0],[2880,-47,137],[3240,-52,33],[3645,-36,-36],[4320,-111,78],[4860,-52,9],[6480,-76,77],[7290,-76,-48],[8640,-46,167],[9720,-94,20],[12960,-133,25],[14580,-142,-42],[19440,-183,41],[25920,-103,55],[29160,-262,-73],[38880,-346,82],[58320,-526,-181],[77760,-256,167],[116640,-733,-357],[233280,-742,-703]]]}
const div=(a,b)=>Math.floor(a/b)
const coeff=r=>5*2**div(r,7)*3**(r%7)
function origin(a){
 if(a<=20)return 12
 if(a===29160)return 300
 if(a===38880)return 384
 if(a===58320)return 600
 if(a===77760)return 288
 if(a>=116640)return 768
 return 216
}
const p=(r,i)=>1+512*r+i
for (const h of [1,2]){
if(process.argv.includes('--stdout') && process.argv.at(-1)!==String(h))continue
const keys=new Map(),clauses=[]
function add(key,...c){keys.set(c,key);clauses.push(c)}
const target='IMark/Research/Baseline17Book'+h+'.lean'
const [scales,intervals]=schemes[h],v=5-h
for(let r=0;r<49;r++){
 const a=coeff(r),o=origin(a),span=intervals.find(t=>t[0]===a)
 if(!span)continue
 for(let t=span[1];t<=span[2];t++){
  const i=t+o,b=8*a+t
  if(i<0||i>=512||b<5)throw Error('outside selected row')
  const key=1+8*(r*512+i)
  const z=p(r,i),x=p(r,i-h),y=p(r,i-v)
  let opts=[z,x,y],play=i>=v&&a%6===0
  if(i>=h)add(key+1,-z,-x)
  if(i>=v)add(key+2,-z,-y)
  for(let d=2;d<=3;d++){
   if(a%d!==0||b%d!==0)continue
   const j=t/d+origin(a/d)
   if(j<0||j>=512){play=false;continue}
   const w=p(r-(d===2?7:1),j)
   opts.push(w);add(key+d+1,-z,-w)
  }
  if(play)add(key,...opts)
  if(scales.includes(a/30)&&b%30===17){
   const slope=a/30,delta=Math.min(h===1?2:25,div(slope+1,2))
   const q=div(b,30)
   if(q<=8*slope+(h===1?2:5)&&div(q+delta,slope)===8)
    add(key+5,h===1?z:-z)
  }
 }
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


const reduced=search({names:{length:25089},clauses})
const key=[0,...reduced.clauses.map(c=>keys.get(c))]
let cnt=reduced.clauses.length
let a=[null,...reduced.clauses.map(c=>[c,[]])]
const stats={idx:0},kindTally={}
const reference=new Map([...reduced.original.keys()].map((id,i)=>[id,i+1]))
for(let {id,clause,deps} of reduced.proof){
  a[id]=[clause,deps.map(d=>reference.get(d)??d)]
  stats.idx=id
}
const dict=new Map(),rows=[],origRefs=[],rowFor=[],tagged=[]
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
 if(ref){orig++;let g=Math.floor((key[ref]-1)/65536);kindTally[g]=(kindTally[g]||0)+1;continue}
 used++;if(refs[i]>1)learned++,lits+=c.length
 let [a,b]=sources;refs[a]++;refs[b]++
}

// Pack shared subproofs as separately checked backward references.
let books=[],where=[],maxLen=0,maxClause=0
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
if(process.argv.includes('--stats'))console.log({h,books:books.length,inputs:cnt,used,orig,learned,lits,maxLen,maxClause})
if(where[goal]!==books.length-1||rows[goal].lits.length)throw Error('Final clause')
{
const stop=books.length,work=1300
const lines=['import IMark.Research.Baseline17Clause','','/-!',
'# An unconditional cover on the progression 30*n+17, game '+h+'','',
'The resolution proof uses '+stop+' intermediate clauses. The input',
'addresses are decoded in Baseline17Clause. Each row is checked',
'by reduction in the Lean kernel.','-/','',
'namespace IMark.Long.Baseline17.Book'+h+'','', 'open Rank.Transfer.Check','', 'private abbrev input := Baseline17.inputs '+h,'']
let k=0
function tree(b,n=0){
 if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
 let a=tree(b.filter((_,i)=>!(i%2)),n+1)
 let c=tree(b.filter((_,i)=>i%2),n+1)
 let r='(.node '+a+'\n  '+c+')'
 if(n===8&&r.length>1000){let x='page'+(k++);lines.push('private def '+x+' : Book :=\n  '+r+'\n');return x}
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
if(stop===books.length){
 lines.push('', 'set_option maxRecDepth 32768 in',
   'theorem impossible {f : Env} (h : ∀ i, Holds f (input i)) : False :=',
   '  contradiction_of_book (n := '+(stop-1)+') h checked (by decide +kernel)')
}
lines.push('','end IMark.Long.Baseline17.Book'+h+'','')
const output=lines.join('\n')
if(process.argv.includes('--stats'))console.log({source:output.length,learned:reduced.cost})
else if(process.argv.includes('--stdout')){if(process.argv.includes(String(h)))process.stdout.write(output)}
else{
 const saved=fs.readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Certificate text differs')
 console.log('Verified '+target)
}
}


}
