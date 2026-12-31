// Node.js 22+, no npm dependencies. Run from the repository root.
// Pass Lean's CaDiCaL executable as the first argument. The default
// action is read-only. Add --stdout to print regenerated Lean source.

import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'

const solver = process.argv[2] || 'cadical'
const target = 'IMark/Research/AmplificationData.lean'

function factors(d) {
  let b = d
  while (b % 2 === 0) b /= 2
  return [d / b, b]
}

// A(d,r) says x mod d = r. P(d,t) says that x-t is a positive
// multiple of d and its quotient has Grundy value zero.
function problem(u, future, depth, past, divisors) {
  const names = [null], clauses = [], ids = new Map(), tags = new Map()
  function id(type, d, t) {
    const key = [type, d, t].join(',')
    if (!ids.has(key)) {
      ids.set(key, names.length)
      names.push([type, d, t])
    }
    return ids.get(key)
  }
  const A = (d, r) => id('a', d, r % d)
  const P = (d, t) => id('p', d, t)
  function add(tag, ...clause) {
    clauses.push(clause)
    tags.set(clause, tag)
  }

  add([1], A(1,0))
  for (const p of [2,3]) {
    for (let d = 1; d <= p ** depth; d *= p) {
      for (let r = 0; r < d; r++) {
        const parts = Array.from({length:p}, (_, j) => A(p*d, r+j*d))
        add([p+1, d, r], -A(d,r), ...parts)
        for (let i = 0; i < p; i++) {
          add([p+3,d,r+i*d], A(d,r), -parts[i])
          for (let j = i+1; j < p; j++) {
            add([7,p*d,r+i*d,r+j*d], -parts[i], -parts[j])
          }
        }
      }
    }
  }
  add([2], -P(1,future+u))
  add([15], -P(1,future+5-u))
  const radius = past+future
  for (let level = 0; level <= depth; level++) {
    for (let i = 0; i <= level; i++) {
      const a = 2 ** i, b = 3 ** (level-i), d = a*b
      for (let t = 0; t <= radius; t++) {
        if (d === 1 && t < future) continue
        const x = P(d,t)
        const moves = [P(d,t+d*u), P(d,t+d*(5-u)), P(2*d,t), P(3*d,t)]
        if (d === 1 && t % 5 === 0) add([8,1,0,t], -x)
        else add([10,a,b,t], -A(a,t), -A(b,t), x, ...moves)
        for (let j = 0; j < 4; j++) add([11+j,d,0,t], -x, -moves[j])
      }
    }
  }
  for (let q = 1, n = names.length; q < n; q++) {
    const [type,d,t] = names[q]
    if (type !== 'p') continue
    const [a,b] = factors(d)
    add([9,d,a,t], -q, A(a,t))
    add([9,d,b,t], -q, A(b,t))
    if (divisors.includes(d) && t % 5 === 0 && t <= radius) {
      add([8,d,0,t], -q)
    }
  }
  return { names, clauses, tags }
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
  let current = problem
  let best
  for (let pass = 0; pass < 8; pass++) {
    const next = trim(current)
    if (!best || next.cost < best.cost) best = next
    if (next.clauses.length === current.clauses.length) break
    current = next
  }
  return best
}

function encode(u, tags, { names, original, proof }) {
  let start = 1
  function primary(c) {
    const [tag, a=0, b=0, t=0] = tags.get(c)
    if (tag === 10) start = Math.max(start, t+a*b*(5-u)+1)
    const n = 8*(16*(a+32768*(b+32768*t))+tag)+1
    if (!Number.isSafeInteger(n) || a >= 32768 || b >= 32768) throw Error('Bad encoding')
    return n
  }
  function literal(x) {
    const [type,d,t] = names[Math.abs(x)]
    const b = 2*t + Number(type === 'a')
    if (b >= 10000000) throw Error('Offset too large')
    return 2*(10000000*d+b) + Number(x < 0)
  }
  const history = new Map(), steps = []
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
    steps.push([clause.map(literal), hints])
  }
  if (steps.at(-1)[0].length) throw Error('Last derived clause is not empty')
  return { u, start, steps }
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

function format({ u, start, steps }, past, future, divisors) {
  const id = String(u) + (5-u)
  const params = [u, 5-u, start, past, future, '[' + divisors.join(',') + ']']
  return 'def cfg' + id + ' : Config := ⟨' + params.join(', ') + '⟩\n\n'
    + 'private noncomputable def data' + id + ' : List Step := [\n'
    + steps.map(([xs, rs]) => '  (' + vector(xs) + ',\n    ' + vector(rs) + ')').join(',\n')
    + ']\n\nset_option maxHeartbeats 32000000 in\nset_option maxRecDepth 32768 in\n'
    + 'private theorem checked' + id + ' : check cfg' + id + ' data' + id
    + ' = true := by decide +kernel\n'
}

const header = "import IMark.Research.Amplification\n\n/-!\n# Certificates for consistency on the centre residue\n\nThe last list in each configuration gives the exact divisors whose\nzero sets are excluded along the target progression.\n-/\n\nnamespace IMark.Long.Amplification\n\nopen ResidueHits (Step)\n\nset_option Elab.async false\nset_option maxRecDepth 65536\n\n"
const footer = "\ntheorem safe14 : Safe cfg14 := sound checked14\n\ntheorem safe23 : Safe cfg23 := sound checked23\n\nend IMark.Long.Amplification\n\n"
const tasks = [[1,225,4,150,[2,3,4,6,9,8,12]], [2,100,4,90,[2,3,4,6,9,18]]]
const sections = tasks.map(([u,f,d,p,divisors]) => {
  const s = problem(u,f,d,p,divisors)
  return format(encode(u, s.tags, search(s)), p, f, divisors)
})
const output = header + sections.join('\n') + footer
if (process.argv.includes('--stdout')) {
  process.stdout.write(output)
} else {
  const saved = readFileSync(target, 'utf8').replaceAll('\r\n', '\n')
  if (saved.trimEnd() !== output.trimEnd()) throw Error('Certificate text differs')
  console.log('Both amplification certificates match ' + target)
}
