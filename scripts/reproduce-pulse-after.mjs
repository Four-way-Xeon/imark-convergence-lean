// A pair of nearby permanent marks after a last losing centre.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-after.mjs [cadical-path] [--stats | --stdout 1..4]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'A pair of nearby permanent marks after a last losing centre.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-after.mjs [cadical-path] [--stats | --stdout 1..4]',
  'The executable defaults to cadical on PATH.',
  'By default the script rebuilds and compares the four checked-in certificates.',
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
    !(args.length === 2 && args[0] === '--stdout' && /^[1-4]$/.test(args[1]))) {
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

for (let part=1;part<=4;part++) {
if (args[0]==='--stdout' && Number(args[1])!==part) continue
const path='IMark/Research/PulseAfterProof'+part+'.lean'
const lines=['import IMark.Research.PulseAfterCheck','','/-!',
'# Certificates for a close pair after a last centre','',
'The parameter k is arbitrary. The last centre is d*(k+64)+r.',
'-/','','namespace IMark.Long.Pulse.After.Check','','open ResidueHits','']
const cases = [
 [30,0,20,[]],
 [30,20,20,[]],
 [120,5,65,[[120,9],[120,19],[180,-1],[180,29],[360,-31],[360,-1]]],
 [360,15,65,[[540,-1],[540,59],[720,29],[720,39]]],
 [360,25,65,[[540,59],[540,89],[720,19],[720,49],[720,59]]],
 [360,35,65,[[360,39],[360,49],[540,29],[540,59],[540,89],[720,49],[720,59],[720,79]]],
 [360,40,65,[[360,59],[360,89],[540,89],[540,119],[720,49],[720,79],[1080,89],[1080,119]]],
 [360,45,65,[[360,49],[360,59],[720,89],[720,119],[1080,89],[1080,119]]],
 [360,55,40,[[540,59],[540,89],[810,119],[810,149]]],
 [360,65,65,[[360,69],[360,79],[540,89],[540,119],[720,109],[720,139],[1080,149],[1080,179]]],
 [360,70,40,[[720,109],[720,139],[720,149],[1080,179],[1080,209]]],
 [360,75,115,[[540,-1],[540,59],[540,79],[540,89],[540,119],[1080,149],[1080,179]]],
 [360,85,90,[[360,89],[360,119],[360,149],[720,149],[720,169],[720,179],[1080,179],[1080,239]]],
 [360,95,40,[[360,99],[360,109],[540,119],[540,179],[720,179],[720,199]]],
 [360,100,155,[[720,109],[720,169],[720,199],[1080,179],[1080,209],[1080,239],[1080,269],[1080,299]]],
 [360,105,20,[[720,209],[720,219]]],
 [360,115,40,[[540,149],[540,179]]],
 [360,135,90,[[540,149],[540,179],[540,269],[720,199],[720,239]]],
 [360,155,65,[[360,159],[360,169],[540,209],[540,239],[540,269],[720,319],[720,329]]],
 [360,160,40,[[360,169],[360,179],[720,289],[720,319],[720,329]]],
 [360,165,40,[[360,169],[360,179],[540,239],[540,269]]],
 [360,175,40,[[360,179],[360,189],[540,239],[540,269],[720,349],[720,359]]],
 [360,185,40,[[360,189],[360,199],[540,269],[540,299],[720,349],[720,379]]],
 [360,190,90,[[1080,509],[1080,539],[1080,569]]],
 [360,195,40,[[540,269],[540,329],[720,389],[720,399]]],
 [360,205,65,[[540,329],[540,359],[720,409],[720,419]]],
 [360,215,40,[[360,219],[360,229],[540,299],[540,359]]],
 [360,220,155,[[360,239],[360,269],[540,359],[540,389],[720,409],[720,439],[1080,539],[1080,569]]],
 [360,225,65,[[360,229],[360,239],[720,449],[720,479],[1080,629],[1080,659]]],
 [360,235,40,[[540,359],[540,389]]],
 [360,250,40,[[720,499],[720,509],[1080,719],[1080,749]]],
 [360,255,155,[[540,329],[540,359],[540,389],[1080,659],[1080,689],[1080,719]]],
 [360,275,65,[[360,279],[360,289],[540,389],[540,419],[540,449],[720,529],[720,539],[720,559]]],
 [360,280,115,[[360,299],[360,329],[540,419],[540,479],[720,529],[720,559],[1080,779],[1080,809],[1080,839]]],
 [360,285,20,[[720,569],[720,579]]],
 [360,295,40,[[540,419],[540,449]]],
 [360,305,65,[[360,309],[360,319],[540,449],[540,479],[720,589],[720,619],[1080,869],[1080,899]]],
 [360,310,40,[[720,589],[720,619],[720,629],[1080,899],[1080,929]]],
 [360,315,90,[[540,389],[540,419],[540,449],[720,599],[720,619]]],
 [360,325,40,[[360,329],[360,359],[720,649],[720,659]]],
 [360,335,40,[[360,339],[360,349],[540,479],[540,509],[540,539]]],
 [360,340,40,[[360,349],[360,359],[720,649],[720,679],[720,689]]],
 [360,345,40,[[360,349],[360,359],[720,689],[720,699]]],
 [360,355,40,[[360,359],[360,369],[540,539],[540,569]]],
 [2160,10,40,[[4320,19],[4320,59],[6480,-1],[6480,29]]],
 [2160,130,115,[[2160,139],[2160,149],[2160,179],[2160,189],[2160,209],[3240,239],[3240,259],[3240,269],[4320,149],[4320,259]]],
 [2160,145,115,[[2160,149],[2160,179],[2880,269],[2880,289],[4320,289],[4320,299]]],
 [2160,265,90,[[4320,509],[4320,529],[4320,539],[4320,599],[6480,719],[6480,779]]],
 [2160,370,115,[[2160,389],[2160,449],[4320,739],[4320,779],[6480,1079],[6480,1109]]],
 [2160,490,115,[[2160,509],[2160,539],[2160,569],[3240,809],[3240,839],[4320,979],[4320,1049]]],
 [2160,505,155,[[4320,1009],[4320,1049],[4320,1139]]],
 [2160,625,90,[[4320,1229],[4320,1249],[4320,1259],[6480,1799],[6480,1859]]],
 [2160,730,40,[[4320,1459],[4320,1499],[6480,2159],[6480,2189]]],
 [2160,850,115,[[2160,869],[2160,899],[3240,1349],[3240,1369]]],
 [2160,865,40,[[2160,869],[2160,899],[4320,1729],[4320,1769]]],
 [2160,985,90,[[4320,1949],[4320,1969],[4320,1979],[6480,2879],[6480,2939]]],
 [2160,1090,40,[[4320,2179],[4320,2219],[6480,3239],[6480,3269]]],
 [2160,1210,115,[[2160,1229],[2160,1259],[2160,1269],[2160,1289],[3240,1889],[3240,1919],[4320,2309],[4320,2419]]],
 [2160,1225,115,[[2160,1229],[2160,1259],[2880,1709],[2880,1729],[4320,2449],[4320,2459]]],
 [2160,1345,115,[[4320,2599],[4320,2669],[4320,2689],[4320,2699],[4320,2759],[6480,3959],[6480,4019]]],
 [2160,1450,155,[[2160,1469],[2160,1529],[2160,1589],[4320,2899],[4320,2939],[6480,4319],[6480,4349]]],
 [2160,1570,115,[[2160,1589],[2160,1619],[2160,1649],[3240,2429],[3240,2459],[4320,3139],[4320,3209]]],
 [2160,1585,155,[[4320,3169],[4320,3179],[4320,3299]]],
 [2160,1705,90,[[4320,3389],[4320,3409],[4320,3419],[6480,5039],[6480,5099]]],
 [2160,1810,40,[[4320,3619],[4320,3659],[6480,5399],[6480,5429]]],
 [2160,1930,115,[[2160,1949],[2160,1979],[3240,2969],[3240,2999]]],
 [2160,1945,40,[[2160,1949],[2160,1979],[4320,3889],[4320,3929]]],
 [2160,2065,65,[[3240,3059],[3240,3089],[4320,4099],[4320,4109],[4320,4129],[4320,4139],[6480,6149],[6480,6179]]]
]
const cuts=[0,25,45,56,cases.length]
for (const [d,r,width,events] of cases.slice(cuts[part-1],cuts[part])) {
 const mode='at'+d+'x'+r
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t) {
  const b=64*a+t
  if (b<0||b>=10000000) throw Error('Coordinate out of range')
  const code=10000000*a+b
  if (!index.has(code)){ index.set(code,names.length); names.push(code) }
  return index.get(code)
 }
 function add(k,...c){ keys.set(c,k); clauses.push(c) }
 let X=0,Y=0
 while (d%(2**(X+1))===0) X++
 while (d%(3**(Y+1))===0) Y++
 if (5*2**X*3**Y!==d) throw Error('Unexpected denominator')
 for (let i=0;i<=X+4;i++) for(let j=0;j<=Y+4;j++) {
  const a=5*2**i*3**j
  if(a>6*d) continue
  const center=Math.floor(r*a/d)
  for (let t=center-width;t<=center+width;t++) {
   const z=p(a,t),x=p(a,t-2),y=p(a,t-3),k=8*names[z],moves=[z,x,y]
   // Every later centre is nonzero.
   if (a>=d && 64*a+t>64*d+r && t%5===0) add(k+7,-z)
   add(k+2,-z,-x)
   add(k+3,-z,-y)
   for (const divisor of [2,3]) {
    if (a%divisor!==0 || t%divisor!==0) continue
    const q=p(a/divisor,t/divisor)
    add(k+2+divisor,-z,-q)
    moves.push(q)
   }
   if (a%6===0) add(k+6,...moves)
  }
 }
 // A proposed counterexample forbids two specified events at a short gap.
 for (const [a,t] of events) for (const [b,w] of events) {
  const gap=w-t
  if (a!==b || gap<=0 || gap>160) continue
  if (gap%10) throw Error('Unexpected gap')
  const x=p(a,t), y=p(b,w)
  add(256*names[x]+8*(gap/10)+1,-x,-y)
 }
 add(1,p(d,r))
 const reduced=search({names,clauses}), db=new Map(), steps=[]
 const literal=x=>2*names[Math.abs(x)]+(x<0?1:0)
 for(const {id,clause,deps} of reduced.proof){
  const hints=deps.map(d=>reduced.original.has(d)?keys.get(reduced.original.get(d)):8*(steps.length-1-db.get(d)))
  const learned=clause.map(literal)
  if(hints.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('Bad reference')
  db.set(id,steps.length)
  const chunks=[]
  for(let i=0;i<hints.length;i+=8)chunks.push(hints.slice(i,i+8).join(','))
  steps.push('(['+learned.join(',')+'],['+chunks.join(',\n      ')+'])')
 }
 if(args.includes('--stats')) {
  const pairs=reduced.clauses.filter(c=>keys.get(c)>1 && keys.get(c)%8===1)
  console.log(part,mode,steps.length,reduced.cost,pairs.length)
 }
 const spec=d+' '+r
 const limit=reduced.cost>=3000 ? 32768 : 4096
 lines.push('set_option maxRecDepth '+limit+' in','private def '+mode+'Data : List Step := [','  '+steps.join(',\n  ')+']','',
 'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
 'theorem '+mode+' : Reject '+spec+' :=',
 '  sound (data := '+mode+'Data) (by decide +kernel)','')
}
lines.push('end IMark.Long.Pulse.After.Check','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}


}
