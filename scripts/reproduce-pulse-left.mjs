// Two implications for progressions in game 1,4.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-left.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'Two implications for progressions in game 1,4.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-left.mjs [cadical-path] [--stats | --stdout]',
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

const path='IMark/Research/PulseLeftProof.lean'
const lines=['import IMark.Research.PulseLeftCheck','','/-!',
'# Certificates for the two directions of the sample test','',
'The affine period parameter is arbitrary. All original clauses',
'are checked as legal moves or consequences of the hypotheses.',
'-/','','namespace IMark.Long.Pulse.Left.Check','','open ResidueHits','']
for(let active of [true,false]){
 const mode=active?'end':'left'
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t){
  let code=10000000*a+(a+t)
  if(!index.has(code)){index.set(code,names.length);names.push(code)}
  return index.get(code)
 }
 function add(k,...c){keys.set(c,k);clauses.push(c)}
 for(let i=0;i<=6;i++)for(let j=0;j<=6;j++){
  const a=5*2**i*3**j
  for(let t=Math.max(-80,5-a);t<=70;t++){
   const z=p(a,t),x=p(a,t-1),y=p(a,t-4),k=8*names[z],moves=[z,x,y]
   add(k+2,-z,-x);add(k+3,-z,-y)
   for(let d of [2,3]){
    if(a%d!==0||t%d!==0)continue
    let q=p(a/d,t/d);add(k+2+d,-z,-q);moves.push(q)
   }
   if(a%6!==0)continue
   add(k+6,...moves)
   const m=a/30
   if(t===-13&&(active?[12,216]:[4,6,9,12,18]).includes(m))add(16*m+1,active?-z:z)
   if(active&&t===17&&[24,72,108,216].includes(m))add(16*m+9,z)
   if(!active&&t===-3&&m===12)add(7,-z)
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

 const reduced=search({names,clauses}), db=new Map(), steps=[]
 const samples=[]
 for(const c of reduced.clauses)if(keys.get(c)%8===1)samples.push([Math.floor(keys.get(c)/16),keys.get(c)%16===1?-13:17])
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
 'theorem '+mode+'Checked : UnitProof.check (input '+active+') '+mode+'Data = true := by decide +kernel','')
}
lines.push('end IMark.Long.Pulse.Left.Check','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}
