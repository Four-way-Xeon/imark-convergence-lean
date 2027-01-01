// Short sample tests forcing a binary reset.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-reset.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'Short sample tests forcing a binary reset.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-reset.mjs [cadical-path] [--stats | --stdout]',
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

const path='IMark/Research/PulseResetProof.lean'
const lines=['import IMark.Research.PulseResetCheck','','/-!',
'# Recognition of two short resetting patterns','',
'Each sample is compared with one of the first four positive',
'samples. The final clause denies at least one of three specified',
'losses. All comparisons and game clauses are verified by Lean.',
'-/','','namespace IMark.Long.Pulse.ResetTest','','open ResidueHits','']
for(let u of [1,2]){
 const mode=u===1?'first':'second'
 const I=4,J=2,W=116,neg=20
 const picks=u===1?[[1,1],[2,1],[3,1],[3,2],[4,1],[4,2],[6,1],[6,2],[6,4],[12,4]]
    :[[3,1],[4,1],[6,1],[6,2],[9,1],[12,1],[12,2],[12,3],[18,1],[18,2],[36,3],[36,4]]
 const v=5-u,off=19-6*u
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t){
  let code=10000000*a+(a+t)
  if(!index.has(code)){index.set(code,names.length);names.push(code)}
  return index.get(code)
 }
 function add(k,...c){keys.set(c,k);clauses.push(c)}
 const sign=r=>u===1?(r<=2?1:-1):(r===2||r===3?1:-1)
 for(let i=-1;i<=I;i++)for(let j=-1;j<=J;j++){
  const a=5*2**(i+1)*3**(j+1)
  for(let t=Math.max(-neg,5-a);t<=W;t++){
   const z=p(a,t),x=p(a,t-u),y=p(a,t-v),k=8*names[z],moves=[z,x,y]
   add(k+2,-z,-x);add(k+3,-z,-y)
   for(let d of [2,3]){
    if(a%d!==0||t%d!==0)continue
    let q=p(a/d,t/d);add(k+2+d,-z,-q);moves.push(q)
   }
   if(a%6!==0)continue
   add(k+6,...moves)
   const r=(t+off)/30,m=a/30
   if(picks.some(([b,t])=>b===m&&t===r))
     add(8*(8*m+r)+1,sign(r)*z)
  }
 }
 if(u===1)add(7,-p(60,17),-p(60,19),-p(90,27))
 else add(7,-p(90,25),-p(90,26),-p(60,17))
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
 for(const c of reduced.clauses)if(keys.get(c)%8===1)samples.push([Math.floor(keys.get(c)/64),Math.floor(keys.get(c)/8)%8])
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
 if(args.includes('--stats')) console.log({mode, proof: steps.length, hints: reduced.cost, samples})
 lines.push('private def '+mode+'Data : List Step := [','  '+steps.join(',\n  ')+']','',
 'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
 'theorem '+mode+'Checked : UnitProof.check (input '+u+') '+mode+'Data = true := by decide +kernel','')
}
lines.push('end IMark.Long.Pulse.ResetTest','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}
