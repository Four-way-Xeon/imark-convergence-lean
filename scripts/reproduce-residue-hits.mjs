// Node.js 22+, no npm dependencies. Run from the repository root.
// Give the path to Lean's CaDiCaL as the first argument. By default
// compare the regenerated text with the checked-in file. Use --stdout
// to print it instead. The Lean build itself needs none of these tools.

import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'

const solver = process.argv[2] || 'cadical'
const target = 'IMark/Research/ResidueHitData.lean'

// A variable at (d,t) denotes a zero at Q/d + t. Q is a multiple of
// every denominator, of both exact divisors, and of five. Its final
// symbolic value is fixed after trimming the proof.
function problem(u, r, width, denominator) {
  const names = [null]
  const ids = new Map()
  const clauses = []
  function variable(d, t, level) {
    const key = d + ',' + t
    if (!ids.has(key)) {
      const id = names.length
      ids.set(key, id)
      names.push([d, t])
      if ((t - r) % 5 === 0 && level <= 13) clauses.push([-id])
    }
    return ids.get(key)
  }
  // The enumeration order and unused variable numbers are retained
  // to reproduce the exact solver input used in the search.
  for (let level = 0; level <= 13; level++) {
    for (let i = 0; i <= level; i++) {
      const d = 2 ** i * 3 ** (level - i)
      for (let t = Math.ceil(-width / (4 * d)); t <= width / d; t++) {
        const x = variable(d, t, level)
        const moves = [variable(d, t-u, level), variable(d, t-5+u, level)]
        if (t % 2 === 0) moves.push(variable(2*d, t/2, level+1))
        if (t % 3 === 0) moves.push(variable(3*d, t/3, level+1))
        for (const y of moves) clauses.push([-x, -y])
        clauses.push([x, ...moves])
      }
    }
  }
  const admissible = x => denominator % names[Math.abs(x)][0] === 0
  return { names, clauses: clauses.filter(c => c.every(admissible)) }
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

function gcd(a, b) {
  return b ? gcd(b, a % b) : a
}

function encode(u, r, { names, clauses, original, proof }) {
  const denominators = new Set(clauses.flat().map(x => names[Math.abs(x)][0]))
  const top = 30 * [...denominators].reduce((a, b) => a*b/gcd(a,b), 1)
  const slopes = new Set()
  let extra = 0
  function point(x) {
    const [d, t] = names[Math.abs(x)]
    const a = top / d, b = a + t
    const code = a * 10000000 + b
    if (a % 30 || b <= 5 || b >= 10000000 || !Number.isSafeInteger(8*code+6)) {
      throw Error('Point outside the encoding')
    }
    return { a, b, code }
  }
  function primary(c) {
    const { a, b, code } = point(c[0])
    if (c.length === 1) {
      if (c[0] >= 0 || b % 5 !== r || a > 2*b || 2*b >= 3*a) throw Error('Bad target')
      slopes.add(a)
      extra = Math.max(b, extra)
      return 8*code + 1
    }
    if (c[0] > 0) return 8*code + 6
    const [d, t] = names[-c[0]], [e, z] = names[-c[1]]
    if (d === e) return 8*code + (t-z === u ? 2 : 3)
    if (e === 2*d) return 8*code + 4
    if (e === 3*d) return 8*code + 5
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
  return { u, r, extra, slopes: [...slopes].sort((a,b) => a-b), steps }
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

function format({ u, r, extra, slopes, steps }) {
  const id = String(u) + r
  const params = [u, 5-u, r, slopes[0], slopes.at(-1), extra]
  return 'def spec' + id + ' : Spec := ⟨' + params.join(', ') + ',\n    '
    + vector(slopes) + '⟩\n\n'
    + 'private noncomputable def data' + id + ' : List Step := [\n'
    + steps.map(([xs, rs]) => '  (' + vector(xs) + ',\n    ' + vector(rs) + ')').join(',\n')
    + ']\n\nset_option maxHeartbeats 16000000 in\nset_option maxRecDepth 32768 in\n'
    + 'private theorem checked' + id + ' : check spec' + id + ' data' + id
    + ' = true := by decide +kernel\n\n'
    + 'theorem hit' + id + ' (k : Nat) : Hit spec' + id + ' k :=\n'
    + '  sound (by decide) (by decide) checked' + id + ' k\n'
}

const header = "import IMark.Research.ResidueHits\n\n/-!\n# Checked affine covers for four game and residue pairs\n\nEach name ends in the smaller subtraction and then the target residue.\nThe encoding is documented in `IMark.Research.ResidueHits`. The data\ncontain only proof hints. Each `checked` theorem reruns the entire\nchecker in the Lean kernel.\n-/\n\nnamespace IMark.Long.ResidueHits\n\nset_option Elab.async false\nset_option maxRecDepth 65536\n\n"
const tasks = [[1,1,2000,144], [1,4,6000,216], [2,2,6000,432], [2,3,2000,108]]
const sections = tasks.map(([u,r,w,d]) => format(encode(u, r, search(problem(u,r,w,d)))))
const output = header + sections.join('\n') + '\nend IMark.Long.ResidueHits\n'
if (process.argv.includes('--stdout')) {
  process.stdout.write(output)
} else {
  const saved = readFileSync(target, 'utf8').replaceAll('\r\n', '\n')
  if (saved.trimEnd() !== output.trimEnd()) throw Error('Certificate text differs')
  console.log('All four certificates match ' + target)
}
