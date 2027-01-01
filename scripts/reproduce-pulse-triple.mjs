// Three tests on ternary chains in game 1,4.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-triple.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'Three tests on ternary chains in game 1,4.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-triple.mjs [cadical-path] [--stats | --stdout]',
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

const path='IMark/Research/PulseTripleProof.lean'
const lines=['import IMark.Research.PulseTripleCheck','','/-!',
'# Three finite implications on ternary chains','',
'The first implication doubles the base. The other two recognize',
'chains of losses from selected samples. The checks use the rules',
'of the game at exact affine heaps and the given sample bits.',
'-/','','namespace IMark.Long.Pulse.Left.Triple','','open ResidueHits','']
const configs=[
 ['double',5,2,6,6,78],
 ['adjacent',3,3,5,7,85],
 ['paired',2,3,4,7,85],
]
for(const [mode,A,B,I,J,W] of configs){
 const unit=5*2**A*3**B
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t){
  let code=10000000*a+(a+t)
  if(!index.has(code)){index.set(code,names.length);names.push(code)}
  return index.get(code)
 }
 function add(k,...c){keys.set(c,k);clauses.push(c)}
 for(let i=0;i<=I;i++)for(let j=0;j<=J;j++){
  const a=5*2**i*3**j
  if(a>9500000)continue
  for(let t=Math.max(-W,5-a);t<=70;t++){
   const z=p(a,t),x=p(a,t-1),y=p(a,t-4),k=8*names[z],moves=[z,x,y]
   add(k+2,-z,-x);add(k+3,-z,-y)
   for(let d of [2,3]){
    if(a%d!==0||t%d!==0)continue
    let q=p(a/d,t/d);add(k+2+d,-z,-q);moves.push(q)
   }
   if(a%6!==0)continue
   add(k+6,...moves)
   const m=a/30

   const f=a/unit
   let given=false,bad=false
   if(mode==='double'){
    given=t===-3&&[1,3,9,27,81].includes(f)
    bad=t===-3&&f===18
   }
   if(mode==='adjacent'){
    given=t===-13&&[1,3,9,81].includes(f)||t===17&&[9,27].includes(f)
    bad=t===-3&&f===1
   }
   if(mode==='paired'){
    given=t===-13&&[27,2,6,18,54].includes(f)
    bad=t===-3&&f===2
   }
   if(given)add(32*f+(t===17?9:t===-3?17:1),z)
   if(bad)add(7,-z)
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

 const reduced=search({names,clauses})
 const db=new Map(), steps=[]
 const samples=[]
 for(const c of reduced.clauses)if(keys.get(c)%8===1)samples.push([Math.floor(keys.get(c)/32),[-13,17,-3][Math.floor(keys.get(c)/8)%4]])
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
 if(args.includes('--stats')) console.log({mode,proof:steps.length,cost:reduced.cost,samples})
 lines.push('private def '+mode+'Data : List Step := [','  '+steps.join(',\n  ')+']','',
 'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
 'theorem '+mode+'Checked : UnitProof.check (input '+mode+') '+mode+'Data = true := by decide +kernel','')
}
lines.push('end IMark.Long.Pulse.Left.Triple','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}
