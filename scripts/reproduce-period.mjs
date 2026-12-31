// Node.js 22+, no npm dependencies. Run from the repository root with
// the path to the CaDiCaL binary supplied by Lean as first argument.
// Rebuilds the certificates by trimming the dependency graph of LRAT proofs.
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
const solver = process.argv[2] || 'cadical'
const target = 'IMark/Research/PeriodCopyData.lean'
const O = 216
function problem(u,d,D,W,exponent,t){
 const v=5-u,e=6/d
 const C=[],vars=[null],ids=new Map(),labels=[]
 const add=(r,q,s,j,...c)=>{C.push(c);labels.push([r,q,s,j])}
 function id(...xs){let k=xs.join(',');if(!ids.has(k)){ids.set(k,vars.length);vars.push(xs)}return ids.get(k)}
 const p=(r,q,s)=>id(q===1?0:r,q,s)
 const mod=(n,d)=>(n%d+d)%d
 for(let a=0;a<d**D;a++){
  let r=t+a*e**exponent
  for(let i=0;i<=(d===2?D:exponent);i++)for(let j=0;j<=(d===2?exponent:D);j++){
   let q=2**i*3**j,force=i<(d===2?D:exponent)&&j<(d===2?exponent:D)
   let L=Math.max(Math.ceil(W/q),9)
   for(let o=-L;o<=L;o++){
    let s=o*q-mod(r,q),z=p(r,q,s),f=[p(r,q,s-q*u),p(r,q,s-q*v)]
    for(let h of [2,3])if((r+s)%(h*q)===0&&(h===2?i<(d===2?D:exponent):j<(d===2?exponent:D)))f.push(p(r,q*h,s))
    if(force)add(r,q,s,1,z,...f)
    add(r,q,s,2,-z,-f[0]);add(r,q,s,3,-z,-f[1])
    for(let j=2;j<f.length;j++)add(r,q,s,4+Number(vars[f[j]][1]===3*q),-z,-f[j])
   }
  }
 }
 for(let a of [0,u,v])add(0,0,-a,6,-p(0,1,-a))
 return {clauses:C,names:vars,labels:new Map(C.map((c,i)=>[c,labels[i]]))}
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
  for (let pass = 0; pass < 8; pass++) {
    const next = trim(current)
    if (!best || next.cost < best.cost) best = next
    if (next.clauses.length === current.clauses.length) break
    current = next
  }
  return best
}


function encode(u,d,D,W,exponent,t){
 const prob=problem(u,d,D,W,exponent,t)
 const {names,clauses,original,proof}=search(prob)
 const e=(6/d)**exponent,M=e*d**D
 const code=(a,b)=>{
    if(!Number.isInteger(a)||!Number.isInteger(b)||a<0||b<0||b>=1e7||a>65535)throw Error('Code: '+[a,b])
    return a*10000000+b
 }
 function point(x){
    let [r,q,offset]=names[Math.abs(x)]
    return q===1?code(0,O+offset):code(256*M/q+r,(O+r+offset)/q)
 }
 function primary(c){
    let [r,q,offset,tag]=prob.labels.get(c)
    if(tag===6)return 8*code(0,O+offset)+tag
    if(q===1&&Math.abs(offset)>O-5)throw Error('Off: '+offset)
    const b=(O+r+offset)/q
    if(b<5-u)throw Error('base: '+[r,q,offset,b])
    return 8*code(256*M/q+r,b)+tag
 }
  const history = new Map()
  const steps = []
  for (const { id, clause, deps } of proof) {
    const blocked = new Set(clause)
    const hints = []
    let conflict = false
    for (const j of deps) {
      const c = original.get(j)
      const unknown = c.filter(x => !blocked.has(x))
      if (unknown.length > 1) throw Error('Hint is not unit at ' + id)
      const pos = history.get(j)
      hints.push(pos === undefined ? primary(c) : 8 * (history.size-1-pos))
      if (!unknown.length) {
        conflict = true
        break
      }
      blocked.add(-unknown[0])
    }
    if (!conflict) throw Error('No contradiction at ' + id)
    history.set(id, history.size)
    original.set(id, clause)
    steps.push([clause.map(x => 2*point(x) + Number(x < 0)), hints])
  }
  if (steps.at(-1)[0].length) throw Error('Last derived clause is not empty')
  let id='u'+u+'d'+d+'r'+t
  return {id,u,d,D,t,e,M,steps}
}
function vector(values) {
  const lines = []
  let line = ''
  for (let i = 0; i < values.length; i++) {
    line += values[i] + (i+1 < values.length ? ',' : '')
    if (line.length > 83) {
      lines.push(line)
      line = ''
    }
  }
  if (line) lines.push(line)
  return '[' + lines.join('\n      ') + ']'
}

function format({id,u,d,D,t,e,M,steps}) {
 return 'def s'+id+' : Spec := ⟨'+[u,5-u,M,e,t].join(', ')+'⟩\n\n'
   + 'private noncomputable def data'+id+' : List Step := [\n'
   + steps.map(([xs,rs])=>'  ('+vector(xs)+',\n    '+vector(rs)+')').join(',\n')
   + ']\n\nset_option maxHeartbeats 16000000 in\nset_option maxRecDepth 32768 in\n'
   + 'theorem checked'+id+' : Certified s'+id+' :=\n'
   + '  ⟨data'+id+',by decide +kernel⟩\n'
}
const header = `import IMark.Research.PeriodCopyCheck

/-!
# Checked clauses for the periodic copies

The names indicate smaller subtraction, excluded divisor and base
residue. The data are replayed in the kernel by reverse unit propagation.
-/

namespace IMark.Long.PeriodCopy

open ResidueHits

set_option Elab.async false
set_option maxRecDepth 65536

`
let sections=[]
for(let [u,d,D,W,E]of [[1,2,2,56,2],[2,2,2,56,2],[1,3,2,56,2],[2,3,3,56,3]]){
 for(let t=0;t<(6/d)**E;t++){
   let s=encode(u,d,D,W,E,t)
   let r=format(s);sections.push(r)
   if(process.argv.includes('--stats'))console.log(s.id,s.steps.length,r.length)
 }
}
let output=header+sections.join('\n')+'\nend IMark.Long.PeriodCopy\n'
if(process.argv.includes('--stdout'))process.stdout.write(output)
else if(!process.argv.includes('--stats')){
 let saved=readFileSync(target,'utf8').replaceAll('\r\n','\n')
 if(saved.trimEnd()!==output.trimEnd())throw Error('Certificate text differs')
 console.log('All certificates match '+target)
}
