// A binary reset at a step independent of powers of two.
// Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.
// Default operation compares the generated Lean text without writing files.
// node scripts/reproduce-pulse-odd.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'
const help = [
  'A binary reset at a step independent of powers of two.',
  'Run from the repository root with Node.js 22+ and CaDiCaL 3.0.1.',
  'node scripts/reproduce-pulse-odd.mjs [cadical-path] [--stats | --stdout]',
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

const path='IMark/Research/PulseOddProof.lean'
const lines=['import IMark.Research.PulseOddCheck','','/-!',
'# A reset forced by seventeen marked samples','',
'The true game and the trial history have separate coordinates.',
'The trial uses the genuine division values at every move.',
'-/','','namespace IMark.Long.Pulse.Left.OddCheck','','open ResidueHits','']
{
 const base=1,B=39,mode='trial'
 const W=90
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t){
  let code=10000000*a+(a*base+t)
  if(!index.has(code)){index.set(code,names.length);names.push(code)}
  return index.get(code)
 }
 function add(k,...c){keys.set(c,k);clauses.push(c)}
 const width=180*base
 function rule(a,t,z,x,y,index){
  const k=index*8,moves=[z,x,y]
  add(k+2,-z,-x);add(k+3,-z,-y)
  for(const d of [2,3]){
   if(a%d!==0||t%d!==0)continue
   const q=p(a/d,t/d)
   add(k+2+d,-z,-q)
   moves.push(q)
  }
  if(a%6===0)add(k+6,...moves)
 }
 for(let i=-2;i<=4;i++)for(let j=-1;j<=4;j++){
  const a=5*2**(i+2)*3**(j+1)
  for(let t=Math.max(-W,5-a*base);t<=8;t++){
   const z=p(a,t)
   rule(a,t,z,p(a,t-1),p(a,t-4),names[z])
   if(i>=0&&j>=0&&t===-13&&[1,2,3,6,9,12,18,27,36,54,72,81,108,162,216,324,648].includes(a/60))add(8*(a/60)+1,z)
  }
 }
 const trial=t=>p(0,width+t)
 for(let t=-B;t<=-16;t++)rule(180,t,trial(t),trial(t-1),trial(t-4),width+t)
 add(7,trial(-19),-trial(-18),trial(-17),trial(-16))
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
 for(const c of reduced.clauses)if(keys.get(c)%8===1)samples.push(Math.floor(keys.get(c)/8))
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
 'theorem '+mode+'Checked : UnitProof.check input '+mode+'Data = true := by decide +kernel','')
}
lines.push('end IMark.Long.Pulse.Left.OddCheck','')
const source=lines.join('\n')
if(args.includes('--stdout'))process.stdout.write(source)
else if(!args.includes('--stats')){
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs')
 console.log('Verified '+path)
}
