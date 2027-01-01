// A later loss one below a multiple of forty.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-forty.mjs [cadical-path] [--stats | --stdout 1..8]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'A later loss one below a multiple of forty.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-forty.mjs [cadical-path] [--stats | --stdout 1..8]',
  'The executable defaults to cadical on PATH.',
  'By default the script rebuilds and compares the eight checked-in certificates.',
  '--stats reports the proof size. --stdout N prints the Lean source for part N.',
  'Neither mode changes any files.'
].join('\n')
const args = process.argv.slice(2)
const solver = args.length && !args[0].startsWith('--') ? args.shift() : 'cadical'
if (args.length === 1 && args[0] === '--help') {
  console.log(help)
  process.exit(0)
}
if (args.length && !(args.length === 1 && args[0] === '--stats') &&
    !(args.length === 2 && args[0] === '--stdout' && /^[1-8]$/.test(args[1]))) {
  console.error(help)
  process.exit(2)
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

// Row numbers are packed into the input checker. The verified code
// rechecks the slope and intercept at every division independently.
const slopes=[]
for(let i=0;i<=9;i++)for(let j=0;j<=8;j++){
 const a=5*2**i*3**j
 if(a<=77760)slopes.push(a)
}
const cases=[
 [1080,479,210],
 [1080,159,210],
 [1080,519,210],
 [1080,879,210],
 [1080,639,210],
 [1080,999,210],
 [1080,719,210],
 [2160,1479,210],
 [2160,759,210],
 [2160,79,210],
 [2160,1159,210],
 [2160,439,210],
 [2160,1519,210],
 [2160,799,210],
 [2160,1879,210],
 [2160,119,210],
 [2160,1199,210],
 [2160,1919,210],
 [2160,1279,210],
 [2160,559,210],
 [2160,1639,210],
 [2160,1999,210],
 [2160,239,210],
 [2160,1319,210],
 [2160,599,210],
 [2160,1679,210],
 [2160,279,210],
 [2160,1359,210],
 [2160,319,210],
 [2160,1399,210],
 [2160,679,210],
 [2160,1759,210],
 [2160,1039,210],
 [2160,2119,210],
 [2160,1439,210],
 [2160,2159,210],
 [4320,39,210],
 [4320,2199,210],
 [4320,1119,210],
 [4320,399,210],
 [4320,2559,210],
 [4320,1839,160],
 [4320,3999,160],
 [4320,839,160],
 [4320,2999,160],
 [4320,199,160],
 [4320,2359,160],
 [4320,919,210],
 [4320,3079,210],
 [4320,959,160],
 [4320,2039,160],
 [4320,4199,160],
 [4320,359,210],
 [4320,3239,210],
 [12960,3279,210],
 [12960,7599,160],
 [12960,11919,105],
 [12960,3119,160],
 [12960,7439,160],
 [12960,11759,160],
 [12960,2519,210],
 [12960,6839,210],
 [12960,11159,210],
 [12960,1079,105],
 [12960,5399,105],
 [12960,9719,105]
]
const cuts=[0,12,20,30,39,45,52,57,66]
for(let part=1;part<=8;part++){
 if(args.includes('--stdout') && Number(args[1])!==part)continue
 const path='IMark/Research/PulseFortyBook'+part+'.lean'
 const linesAll=['import IMark.Research.PulseFortyClause','','/-!',
   '# A later loss on the progression 40*n-1, part '+part,'',
   'Each resolution proof applies to an arbitrary natural quotient',
   'shifted by 64. The arithmetic checks are in PulseFortyClause.',
   '-/','','namespace IMark.Long.Pulse.Forty.Check','','open Rank.Transfer.Check','']
for (const [d,r,width] of cases.slice(cuts[part-1],cuts[part])) {
 const mode='at'+d+'x'+r
 const keys=new Map(),clauses=[]
 function p(a,t) {
  const row=slopes.indexOf(a), col=216+t-Math.floor(r*a/d)
  if(row<0||col<0||col>=448) throw Error('Coordinate out of range')
  return 1+448*row+col
 }
 function add(k,...c){ keys.set(c,k); clauses.push(c) }
 let X=0,Y=0
 while (d%(2**(X+1))===0) X++
 while (d%(3**(Y+1))===0) Y++
 const root=p(d,r)
 for (let i=0;i<=X+4;i++) for(let j=0;j<=Y+4;j++) {
  const a=5*2**i*3**j
  if(a>6*d) continue
  const center=Math.floor(r*a/d)
  for (let t=center-width;t<=center+width;t++) {
   const z=p(a,t),x=p(a,t-2),y=p(a,t-3),k=1+8*(z-1),moves=[z,x,y]
   const later=a>=d && 64*a+t>64*d+r
   const marked=a%40===0 && (t+1)%40===0
   const close=a<=6*d && 64*a+t+1<=6*(64*d+r+1)
   if(later && close && marked) add(k+5,-z)
   add(k+1,-z,-x)
   add(k+2,-z,-y)
   for (const divisor of [2,3]) {
    if (a%divisor!==0 || t%divisor!==0) continue
    const q=p(a/divisor,t/divisor)
    add(k+1+divisor,-z,-q)
    moves.push(q)
   }
   if (a%6===0) add(k,...moves)
  }
 }
 add(1+8*(root-1)+6,root)
const reduced=search({names:{length:29121},clauses})
const key=[0,...reduced.clauses.map(c=>keys.get(c))]
let cnt=reduced.clauses.length
let a=[null,...reduced.clauses.map(c=>[c,[]])]
const stats={idx:0}
const reference=new Map([...reduced.original.keys()].map((id,i)=>[id,i+1]))
for(let {id,clause,deps} of reduced.proof){
  a[id]=[clause,deps.map(d=>reference.get(d)??d)]
  stats.idx=id
}
const dict=new Map(),rows=[],rowFor=[]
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
 if(ref){orig++;continue}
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
if(where[goal]!==books.length-1||rows[goal].lits.length)throw Error('Final clause')
{
const stop=books.length,work=1300
const lines=['namespace '+mode,'','private abbrev input := inputs '+d+' '+r,'']
let k=0
function tree(b,n=0){
 if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
 let a=tree(b.filter((_,i)=>!(i%2)),n+1)
 let c=tree(b.filter((_,i)=>i%2),n+1)
 let r='(.node '+a+'\n  '+c+')'
 if(n===6&&r.length>1000){let x='page'+(k++);lines.push('private def '+x+' : Book :=\n  '+r+'\n');return x}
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
{
 lines.push('', 'set_option maxRecDepth 32768 in',
   'theorem impossible {f : Env} (h : ∀ i, Holds f (input i)) : False :=',
   '  contradiction_of_book (n := '+(stop-1)+') h checked (by decide +kernel)')
}
lines.push('','end '+mode,'')
if(args.includes('--stats'))console.log(part,mode,books.length,orig,used,maxLen,maxClause)
linesAll.push(...lines)
}
}
linesAll.push('end IMark.Long.Pulse.Forty.Check','')
const output=linesAll.join('\n')
if(args.includes('--stdout'))process.stdout.write(output)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Different certificate text in '+path)
 console.log('Verified '+path)
}
}
