// Runs of outcomes at heaps congruent to five modulo six.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-runs.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'Runs of outcomes at heaps congruent to five modulo six.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-runs.mjs [cadical-path] [--stats | --stdout]',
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

const path='IMark/Research/PulseRunsProof.lean'
const lines=['import IMark.Research.PulseRunsCheck','','/-!',
'# Bounds on monochromatic runs in one residue class','',
'The positive quotient of the starting index is arbitrary.',
'The zero quotient is checked separately against the opening.',
'-/','','namespace IMark.Long.Pulse.Sixth.Check','','open ResidueHits','']
const cases = [
  ['loss14',1,1,0,3,true],
  ...Array.from({length:6}, (_,r)=>['win14x'+r,1,6,r,10,false]),
  ['win23e',2,2,0,7,false],['win23o',2,2,1,7,false],
  ...[[6,3],[12,0],[12,6],[12,1],[12,7],[12,10],[36,4],[36,28],[72,16],
      [216,52],[216,196],[432,124]].map(([d,r])=>['ban'+d+'x'+r,2,d,r,6,true]),
  ['extend',2,432,340,6,true,true]
]
for (const [mode,u,d,r,len,loss,extra=false] of cases) {
 const width=55, base=d<=6 ? 4 : 1, top=6*d, target=6*r+5
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t) {
  // A point encodes a*k+(base*a+t), with k the quotient less base.
  const code=10000000*a+(base*a+t)
  if (!index.has(code)){ index.set(code,names.length); names.push(code) }
  return index.get(code)
 }
 function add(k,...c){ keys.set(c,k); clauses.push(c) }
 for (let a=1;a<=top;a++) {
  if (top%a) continue
  const center=Math.floor(target*a/top)
  for (let t=Math.max(center-width,5-base*a);t<=center+Math.floor(6*len*a/top)+width;t++) {
   const z=p(a,t),x=p(a,t-u),y=p(a,t-5+u),k=8*names[z],moves=[z,x,y]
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
 for (let i=0;i<len;i++) add(8*i+1,(loss?1:-1)*p(top,target+6*i))
 if (extra) add(8*len+1,-p(top,target+6*len))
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
 if(args.includes('--stats')) console.log(mode,steps.length,reduced.cost)
 const spec='⟨'+[u,d,r,len,loss,extra].join(',')+'⟩'
 lines.push('set_option maxRecDepth 4096 in','private def '+mode+'Data : List Step := [','  '+steps.join(',\n  ')+']','',
 'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
 'theorem '+mode+' : Reject '+spec+' :=',
 '  sound (data := '+mode+'Data) (by decide) (by decide +kernel) (by decide +kernel)','')
}
lines.push('end IMark.Long.Pulse.Sixth.Check','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}
