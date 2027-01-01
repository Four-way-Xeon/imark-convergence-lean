// Run at repository root with Node.js 22+ and CaDiCaL 3.0.1 on PATH.
// The default check is read-only. --stdout emits the reconstructed Lean module.
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
const args = process.argv.slice(2)
const solver = args.length && !args[0].startsWith('--') ? args.shift() : 'cadical'
if (args.length > 1 || (args.length && !['--stats', '--stdout'].includes(args[0]))) {
  console.error('Usage: node scripts/reproduce-inverse-tail14.mjs [cadical-path] [--stats | --stdout]')
  process.exit(args[0] === '--help' ? 0 : 2)
}
const target = 'IMark/Research/InverseTail14Book.lean'
const tests = [[0,5],[180,7],[180,12],[180,17],[90,22],[90,27],[90,37],[90,42],[90,47],[90,52],[90,57],[90,67],[90,72],[180,77],[90,82],[90,87],[180,97],[180,102],[180,107],[180,167]]
function generate(m,r) {
  const names = [0], ids = new Map(), clauses = []
  function point(i,j,a,b) {
    const key = (a*100 + i*10 + j)*1e7 + b
    if (!ids.has(key)) { ids.set(key, names.length); names.push(key) }
    return ids.get(key)
  }
  const add = (key,...c) => { c.key = key; clauses.push(c) }
  add(1, point(4,4,m,r))
  for (let i=1;i<=7;i++) for (let j=1;j<=7;j++) {
    const a = m*2**(i-4)*3**(j-4)
    if (!Number.isInteger(a) || a>9*m) continue
    const c = m ? Math.floor(a*r/m) : 0
    const first = m ? Math.max(c-200,0) : 1
    const last = m ? Math.min(c+200,9*r+45) : 145
    for (let b=first;b<=last;b++) {
      const q=point(i,j,a,b), key=names[q]*8
      const x=point(i,j,a,b+1), y=point(i,j,a,b+4)
      const rule=[q,x,y]
      add(key+2,-q,-x)
      add(key+3,-q,-y)
      for (const d of [2,3]) if (a%d===0 && b%d===0) {
        const z=point(i-(d===2),j-(d===3),a/d,b/d)
        rule.push(z)
        add(key+d+2,-q,-z)
      }
      if (a%6===0) add(key+6,...rule)
      if (3*a>=4*m && a%30===0 && b>=7 && 3*b>=4*r && b<=(m?9*r:145)
          && [7,12,17,22,27].includes(b%30) && (!m || (Math.max(Math.abs(i-4),Math.abs(j-4))<=2 && 2*i+3*j>=21)))
        add(key+7,-q)
    }
  }
  return { names, clauses }
}
function reduce({names,clauses}) {
  const input = 'p cnf ' + (names.length-1) + ' ' + clauses.length + '\n'
    + clauses.map(c => c.join(' ') + ' 0\n').join('')
  const run = spawnSync(solver, ['-q','--no-binary','--lrat','-','-'], {
    input,encoding:'utf8',windowsHide:true,maxBuffer:128*1024*1024
  })
  if (run.error) throw run.error
  if (run.status!==20) throw Error('Expected UNSAT, exit '+run.status+' '+run.stderr)
  const rows=run.stdout.split('\n').filter(x=>/^\d+ -?\d/.test(x))
    .map(x=>x.trim().split(/\s+/).map(Number))
  const needed=new Set([rows.at(-1)[0]])
  const proof=[]
  for (const row of rows.reverse()) {
    const id=row[0]
    if (!needed.delete(id)) continue
    const end=row.indexOf(0), clause=row.slice(1,end)
    const deps=[]
    for(const hint of row.slice(end+1,-1)) {
      if(hint<=0 || hint>=id) throw Error('Expected RUP')
      needed.add(hint); deps.push(hint)
    }
    proof.push({id,clause,deps})
  }
  const original=new Map([...needed].map(n=>[n,clauses[n-1]]))
  return {names,clauses:[...original.values()],original,proof:proof.reverse()}
}
function compact(input) {
  let current=reduce(input),best=current
  for(let n=0;n<6;n++){
    const next=reduce(current)
    if (cost(next)<cost(best)) best=next
    if (next.clauses.length===current.clauses.length) break
    current=next
  }
  return best
}
const cost=p=>p.proof.reduce((s,v)=>s+v.deps.length,0)
// Translate earlier derived clauses to reverse chronological indices.
// Hints already satisfied in the current partial assignment are redundant.
function encode({names,original,proof}) {
  const refs=new Map()
  const rows=[]
  const literal=n=>names[Math.abs(n)]*2+(n<0)
  for(const {id,clause,deps} of proof) {
    const blocked=new Set(clause), hints=[]
    let done=false
    for(const dep of deps){
      const past=refs.get(dep), c=past?.clause??original.get(dep)
      if(c.some(n=>blocked.has(-n)))continue
      const open=c.filter(n=>!blocked.has(n))
      if(open.length>1)throw Error('non-unit LRAT hint')
      hints.push(past?8*(rows.length-past.index-1):c.key)
      if(open.length===0){done=true;break}
      blocked.add(-open[0])
    }
    if(!done)throw Error('missing conflict')
    refs.set(id,{clause,index:rows.length})
    rows.push([clause.map(literal),hints])
  }
  return rows
}
let text='import IMark.Research.InverseTailCheck\n\n/-!\n# Twenty finite certificates for the first inverse game\n\nThe seed has no free coordinate. Each later certificate applies to\nevery k at once, with the root offset m*k+r.\n-/\n\nnamespace IMark.Long.Inverse.Tail14\n\nopen ResidueHits TailCheck\n\ndef good (r : Nat) := decide (r = 7 ∨ r = 12 ∨ r = 17 ∨ r = 22 ∨ r = 27)\n\ndef seed : Spec := ⟨0,5,7,145,3,good⟩\n\ndef step (m r : Nat) : Spec := ⟨m,r,7,9*r,2,good⟩\n\nset_option maxRecDepth 16384\nset_option maxHeartbeats 16000000\n'
for(const [m,r]of tests){
  const result=compact(generate(m,r))
  const data=encode(result), name=m?'next'+r:'initial'
  if(args[0]==='--stats') console.log({m,r,rows:data.length,hints:data.reduce((s,[,a])=>s+a.length,0)})
  text+='\nprivate def data'+r+' : List Step := [\n'+data.map(([c,h])=>'  (['+c.join(',')+'],['+h.join(',')+'])').join(',\n')+']\n\n'
  text+='theorem '+name+' : Valid 1 4 '+(m?'(step '+m+' '+r+')':'seed')+' :=\n  TailCheck.sound (data := data'+r+') (by decide +kernel)\n'
}
text+='\nend IMark.Long.Inverse.Tail14\n'
if(args[0]==='--stdout')process.stdout.write(text)
else {
  if(readFileSync(target,'utf8').replaceAll('\r\n','\n')!==text) throw Error('Certificate mismatch')
  console.log('Verified '+target)
}
