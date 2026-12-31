// Node.js 22+, no npm dependencies. Run from the repository root.
// Give the path to Lean's CaDiCaL as the first argument. By default
// compare the regenerated text with the checked-in file. Use --stdout
// to print it instead. The Lean build itself needs none of these tools.

import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'

const solver = process.argv[2] || 'cadical'
const target = 'IMark/Research/FlankHalfData.lean'

// A point (a,b) is the heap a*k+b. The centre is 144*k+offset.
// A slope divisible by six lets us list all exact division options.
// Other slopes still admit individual negative edge constraints.
function problem(i) {
  const D = 144, offset = 148+2*i, width = 128
  const names = [null], clauses = [], ids = new Map()
  function p(a,b) {
    const key = a+','+b
    if (!ids.has(key)) {
      ids.set(key,names.length)
      names.push([a,b])
    }
    return ids.get(key)
  }
  for (let d=1; d<=D; d++) if (D%d===0) {
    const a = D/d
    for (let b=Math.max(5,Math.floor((offset-width)/d)-14); b<=(offset+width)/d+14; b++) {
      const x = p(a,b), f = [p(a,b-1),p(a,b-4)]
      for (const q of [2,3]) if (a%q===0 && b%q===0) f.push(p(a/q,b/q))
      for (const y of f) clauses.push([-x,-y])
      if (a%6===0) clauses.push([x,...f])
    }
  }
  for (let b=offset-width; b<=offset+width; b++)
    if ([2,3].includes((b-offset+5*width)%5)) clauses.push([-p(D,b)])
  clauses.push([p(D/2,offset/2)])
  return { names, clauses }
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
  for (let pass = 0; pass < 2; pass++) {
    const next = trim(current)
    if (!best || next.cost < best.cost) best = next
    if (next.clauses.length === current.clauses.length) break
    current = next
  }
  return best
}

function encode({ names, original, proof }) {
  function point(x) {
    const [a,b] = names[Math.abs(x)]
    if (b<0 || b>=4096) throw Error('Unexpected constant')
    return { a, b, code:a*10000000+b }
  }
  function primary(c) {
    const {a,b} = point(c[0])
    const ref = 8*(a*4096+b)
    if (c.length===1) return c[0] > 0 ? 7 : ref+1
    if (c[0]>0) return ref+6
    const {a:e,b:z} = point(c[1])
    if (a===e) return ref+(b-z===1?2:3)
    if (a===2*e) return ref+4
    if (a===3*e) return ref+5
    throw Error('Unexpected edge')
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
    steps.push([clause.map(x => 2*point(x).code + Number(x < 0)), hints])
  }
  if (steps.at(-1)[0].length) throw Error('Last derived clause is not empty')
  return steps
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

function format(i) {
  const steps = encode(search(problem(i)))
  return 'private noncomputable def data' + i + ' : List Step := [\n'
    + steps.map(([xs, rs]) => '  (' + vector(xs) + ',\n    ' + vector(rs) + ')').join(',\n')
    + ']\n\nset_option maxHeartbeats 16000000 in\nset_option maxRecDepth 32768 in\n'
    + 'private theorem checked' + i + ' : test ' + i + ' data' + i
    + ' = true := by decide +kernel\n'
}

const header = 'import IMark.Research.FlankHalfCheck\n\n/-!\n'
  + '# Certificates for the 72 even residues modulo 144\n\n'
  + 'Each checked proof excludes a zero at the half of a centre with a\n'
  + 'gap on the two specified residues. See FlankHalfCheck for the meaning\n'
  + 'of the input clauses and the common interpretation at every k.\n-/\n\n'
  + 'namespace IMark.Long.FlankHalf\n\nopen ResidueHits\n\n'
  + 'set_option Elab.async false\nset_option maxRecDepth 32768\n\n'
const data = Array.from({length:72},(_,i)=>format(i))
function branch(l,r,pad) {
  if (r-l===1)
    return pad+'have h : i = '+l+' := by omega\n'+pad+'subst i\n'
      +pad+'exact ⟨data'+l+',checked'+l+'⟩\n'
  const m = Math.floor((l+r)/2)
  function indent(s) { return pad+'· '+s.slice(pad.length+2) }
  return pad+'by_cases h'+m+' : i < '+m+'\n'
    + indent(branch(l,m,pad+'  ')) + indent(branch(m,r,pad+'  '))
}
const output = header+data.join('\n')
  + '\nset_option maxHeartbeats 4000000 in\n'
  + 'theorem verified (i : Nat) (hi : i < 72) : ∃ steps, test i steps = true := by\n'
  + branch(0,72,'  ') + '\nend IMark.Long.FlankHalf\n'
if (process.argv.includes('--stdout')) {
  process.stdout.write(output)
} else {
  const saved = readFileSync(target, 'utf8').replaceAll('\r\n', '\n')
  if (saved.trimEnd() !== output.trimEnd()) throw Error('Certificate text differs')
  console.log('All 72 certificates match ' + target)
}
