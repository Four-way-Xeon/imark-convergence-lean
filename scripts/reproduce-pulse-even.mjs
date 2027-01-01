// A later mark at a multiple of five or at residue 19 modulo 20.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-even.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'A later mark at a multiple of five or at residue 19 modulo 20.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-even.mjs [cadical-path] [--stats | --stdout]',
  'The executable defaults to cadical on PATH.',
  'By default the script rebuilds and compares the checked-in certificate text.',
  '--stats reports the proof size. --stdout prints the reconstructed Lean source.',
  'Neither mode changes any files.'
].join('\n')
const args = process.argv.slice(2)
const solver = args.length && !args[0].startsWith('--') ? args.shift() : 'cadical'
if (args.length === 1 && args[0] === '--help') {
  console.log(help)
  process.exit(0)
}
if (args.length && !(args.length === 1 && args[0] === '--stats') &&
    !(args.length === 1 && args[0] === '--stdout')) {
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

const path='IMark/Research/PulseEvenProof.lean'
const lines=['import IMark.Research.PulseEvenCheck','','/-!',
'# Certificates that every mark has a later mark','',
'The parameter k is arbitrary. The marked heap is d*(k+32)+r.',
'-/','','namespace IMark.Long.Pulse.Even.Check','','open ResidueHits','']
const cases = [
 [20,19,10,1],
 [60,0,10,1],
 [60,20,10,1],
 [60,30,10,1],
 [60,40,33,3],
 [60,50,10,1],
 [120,10,40,4],
 [120,55,55,4],
 [120,70,40,4],
 [120,95,40,4],
 [120,115,15,2],
 [360,5,24,3],
 [360,15,33,3],
 [360,25,40,4],
 [360,35,40,4],
 [360,65,95,5],
 [360,75,120,5],
 [360,105,15,2],
 [360,125,40,4],
 [360,135,55,4],
 [360,145,120,5],
 [360,155,33,3],
 [360,165,24,3],
 [360,185,24,3],
 [360,195,33,3],
 [360,205,55,4],
 [360,225,75,4],
 [360,245,24,3],
 [360,255,55,4],
 [360,275,33,3],
 [360,285,15,2],
 [360,305,40,4],
 [360,315,75,4],
 [360,325,40,4],
 [360,345,24,3],
 [720,45,95,5],
 [720,85,75,4],
 [720,265,120,5],
 [720,405,145,5],
 [720,445,95,5],
 [720,625,145,5]
]
for (const [d,r,width,depth] of cases) {
 const mode='at'+d+'x'+r
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t) {
  const b=32*a+t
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
 for (let i=0;i<=X+depth;i++) for(let j=0;j<=Y+depth;j++) {
  const a=5*2**i*3**j
  if(a>d*3**depth) continue
  const center=Math.floor(r*a/d)
  for (let t=center-width;t<=center+width;t++) {
   const z=p(a,t),x=p(a,t-2),y=p(a,t-3),k=8*names[z],moves=[z,x,y]
   // A later mark must be absent in the proposed counterexample.
   const later=a>=d && 32*a+t>32*d+r
   const marked=t%5===0 || (a%20===0 && (t+1)%20===0)
   const close=a<=3*d && 32*a+t<=3*(32*d+r)+3
   if(later && close && marked) add(k+7,-z)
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
  const marks=reduced.clauses.filter(c=>keys.get(c)%8===7).map(c=>Math.floor(keys.get(c)/8))
  console.log(mode,steps.length,reduced.cost,marks.length)
 }
 const spec=d+' '+r
 lines.push('set_option maxRecDepth 4096 in','private def '+mode+'Data : List Step := [','  '+steps.join(',\n  ')+']','',
 'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
 'theorem '+mode+' : Reject '+spec+' :=',
 '  sound (data := '+mode+'Data) (by decide +kernel)','')
}
lines.push('end IMark.Long.Pulse.Even.Check','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}
