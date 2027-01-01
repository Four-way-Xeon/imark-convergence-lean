// Reconstruct both implications with Node.js 22+ and CaDiCaL 3.0.1.
// The default compares with the checked-in file. Use --stdout to print.
import { spawnSync } from 'node:child_process'
import fs from 'node:fs'

const args = process.argv.slice(2)
const solver = args.length && !args[0].startsWith('--') ? args.shift() : 'cadical'
if (args.length && !(args.length===1 && args[0]==='--stdout'))
  throw Error('Usage: node scripts/reproduce-pulse-seven.mjs [solver] [--stdout]')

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

const lines=['import IMark.Research.PulseSevenCheck','',
 '/-!','Kernel proofs for all nonnegative k. Rebuild using reproduce-pulse-seven.mjs.','-/','',
 'namespace IMark.Long.Pulse.Sixth.Seven','','open ResidueHits','']
for (const forward of [true,false]) {
 const width=forward?40:80,top=2592,base=0,target=2045,u=2,limit=36
 const names=[null],index=new Map(),keys=new Map(),clauses=[]
 function p(a,t) {
  const code=10000000*a+(base*a+t)
  if (!index.has(code)){ index.set(code,names.length); names.push(code) }
  return index.get(code)
 }
 function add(k,...c){ keys.set(c,k); clauses.push(c) }
 for (let a=1;a<=top;a++) {
  if (top%a) continue
  const center=Math.floor(target*a/top)
  for (let t=Math.max(center-width,5-base*a);t<=center+Math.floor(limit*a/top)+width;t++) {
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
 const toList=(n,fn)=>Array.from({length:n},(_,i)=>fn(i))
 const band=(a,t,n,x)=>toList(n,i=>p(a,t+i)*((x>>BigInt(i))&1n?1:-1))
 const seven=toList(7,i=>p(top,target+6*i))
 const words=[...band(1296,993,51,0x4630c318c3106n),...band(864,662,34,0x88863186n)]
 const probes=[p(864,680),p(864,693),p(1296,1012),p(1296,1034)]
 const [src,dst,name,statement]=forward?[seven,words,'forceWords','seven words']:
    [probes,seven,'forceSeven','probes seven']
 src.forEach((l,i)=>add(8*i+1,l))
 add(7,...dst.map(l=>-l))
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
 lines.push('set_option maxRecDepth 32768 in','private def proof'+name+' : List Step := [',
    '  '+steps.join(',\n  ')+']','',
    'set_option maxRecDepth 32768 in','set_option maxHeartbeats 18000000 in',
    'theorem '+name+' : Entails '+statement+' :=',
    '  sound (data := proof'+name+') (by decide +kernel)','')
}
lines.push('end IMark.Long.Pulse.Sixth.Seven','')
const source=lines.join('\n')
const path='IMark/Research/PulseSevenProof.lean'
if(args[0]==='--stdout')process.stdout.write(source)
else {
 const saved=fs.readFileSync(path,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==source.trimEnd())throw Error('Certificate differs: '+path)
 console.log('Verified '+path)
}
