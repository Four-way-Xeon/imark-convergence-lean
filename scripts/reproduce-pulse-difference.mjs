// A change of outcome at lag 6 or 12 in the two starred games.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-difference.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'A change of outcome at lag 6 or 12 in the two starred games.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-difference.mjs [cadical-path] [--stats | --stdout]',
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

const path='IMark/Research/PulseDifferenceProof.lean'
const lines=['import IMark.Research.PulseDifferenceCheck','','/-!',
'# Certificates for a change of outcome on every smooth grid','',
'The positive multiplier is arbitrary. All original clauses',
'are checked as legal moves or consequences of the hypotheses.',
'-/','','namespace IMark.Long.Pulse.Difference.Check','','open ResidueHits','']
for (const u of [1,2]) {
 const mode = u===1 ? 'first' : 'second'
 const keep = u===1 ? [2,3,4,6,8,9,12,18,36] : [9,12,18,24,36,54,72]
 const width = u===1 ? 90 : 40
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t){
  // a*x+t = a*k+(4*a+t) where x=k+4 and k is arbitrary.
  const code=10000000*a+(4*a+t)
  if(!index.has(code)){index.set(code,names.length);names.push(code)}
  return index.get(code)
 }
 function add(k,...c){keys.set(c,k);clauses.push(c)}
 for (let i=0;i<=10;i++) for (let j=0;j<=6;j++) {
  const a=2**i*3**j
  if (a>(u===1 ? 432 : 648)) continue
  const m=a/6
  for (let t=Math.max(-width,5-4*a);t<=width;t++) {
   const z=p(a,t),x=p(a,t-u),y=p(a,t-5+u),k=8*names[z],moves=[z,x,y]
   add(k+2,-z,-x)
   add(k+3,-z,-y)
   for (const d of [2,3]) {
    if (a%d!==0 || t%d!==0) continue
    const q=p(a/d,t/d)
    add(k+2+d,-z,-q)
    moves.push(q)
   }
   if (a%6===0) add(k+6,...moves)
  }
  // Two implications encode equality of the two outcomes.
  if (keep.includes(m)) {
   const x=p(a,6*u-19),y=p(a,-19)
   add(8*m+1,-x,y)
   add(8*m+7,x,-y)
  }
 }
 const reduced=search({names,clauses}), db=new Map(), steps=[]
 const used=new Set()
 for (const c of reduced.clauses) if([1,7].includes(keys.get(c)%8)) used.add(Math.floor(keys.get(c)/8))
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
 if(args.includes('--stats')) console.log({mode,proof:steps.length,cost:reduced.cost,samples:[...used].sort((a,b)=>a-b)})
 lines.push('set_option maxRecDepth 4096 in','private def '+mode+'Data : List Step := [','  '+steps.join(',\n  ')+']','',
 'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
 'theorem '+mode+'Checked : UnitProof.check (input '+u+') '+mode+'Data = true := by decide +kernel','')
}
lines.push('end IMark.Long.Pulse.Difference.Check','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}
