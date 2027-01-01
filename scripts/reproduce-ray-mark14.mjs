// A permanent primitive mark in the first game after a last centre.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-ray-mark14.mjs [cadical-path] [--stats | --stdout 1..4]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'A permanent primitive mark in the first game after a last centre.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-ray-mark14.mjs [cadical-path] [--stats | --stdout 1..4]',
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
const path='IMark/Research/RayMark14Proof'+part+'.lean'
const lines=['import IMark.Research.RayMark14Check','','/-!',
'# Certificates for a permanent first-game mark','',
'The parameter k is arbitrary. The last centre is d*(k+64)+r.',
'-/','','namespace IMark.Long.FirstEvent14.Mark.Check','','open ResidueHits','']
const cases = [
 [30,0,32],
 [30,20,32],
 [90,5,60],
 [90,10,32],
 [90,45,32],
 [90,75,60],
 [180,15,66],
 [180,25,95],
 [180,35,32],
 [180,40,32],
 [180,65,95],
 [180,85,32],
 [180,105,66],
 [180,125,32],
 [180,130,32],
 [180,145,32],
 [180,155,32],
 [360,115,110],
 [360,235,32],
 [1080,55,170],
 [1080,70,32],
 [1080,175,110],
 [1080,250,32],
 [1080,295,66],
 [1080,340,32],
 [1080,355,32],
 [1080,415,32],
 [1080,430,170],
 [1080,535,32],
 [1080,610,32],
 [1080,655,32],
 [1080,700,66],
 [1080,715,66],
 [1080,775,32],
 [1080,790,32],
 [1080,880,110],
 [1080,895,32],
 [1080,970,66],
 [1080,1015,66],
 [1080,1060,32],
 [1080,1075,32],
 [2160,160,170],
 [2160,520,66],
 [2160,1240,110],
 [2160,1600,220]
]
const cuts=[0,21,33,41,cases.length]
for (const [d,r,width] of cases.slice(cuts[part-1],cuts[part])) {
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
  if(a>9*d) continue
  const center=Math.floor(r*a/d)
  for (let t=center-width;t<=center+width;t++) {
   const z=p(a,t),x=p(a,t-1),y=p(a,t-4),k=8*names[z],moves=[z,x,y]
   // Every later centre is nonzero.
   if (a>=d && 64*a+t>64*d+r && t%5===0) add(k+7,-z)
   // A loss meeting this test would give a persistent label larger than 2L/45.
   const b=64*a+t
   if(a%10===0 && b%10===3 && 3*a>=2*d && 3*b+1>2*(64*d+r) &&
      ((a%15===0&&(b+2)%15!==0)||(a%45===0&&(b+2)%45!==0))) add(k+1,-z)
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
  const marks=reduced.clauses.filter(c=>keys.get(c)>1 && keys.get(c)%8===1)
  console.log(part,mode,steps.length,reduced.cost,marks.length)
 }
 const spec=d+' '+r
 lines.push('set_option maxRecDepth '+(part===4?16384:4096)+' in','private def '+mode+'Data : List Step := [','  '+steps.join(',\n  ')+']','',
 'set_option maxRecDepth 32768 in','set_option maxHeartbeats 24000000 in',
 'theorem '+mode+' : Reject '+spec+' :=',
 '  sound (data := '+mode+'Data) (by decide +kernel)','')
}
lines.push('end IMark.Long.FirstEvent14.Mark.Check','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}


}
