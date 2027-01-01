// Replay the finite nonzero-colour checks from the repository root.
// node scripts/reproduce-inverse-palette.mjs [cadical-path] [--stats | --stdout]
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'

const args = process.argv.slice(2)
const solver = args.length && !args[0].startsWith('--') ? args.shift() : 'cadical'
if (args.length > 1 || (args.length && !['--stats', '--stdout', '--help'].includes(args[0]))) {
  throw Error('Expected an optional CaDiCaL path followed by --stats or --stdout')
}
if (args[0] === '--help') {
  console.log('node scripts/reproduce-inverse-palette.mjs [cadical-path] [--stats | --stdout]')
  console.log('Default compares generated Lean certificates. No mode writes files.')
  process.exit(0)
}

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



function proof(u, r, D, W) {
  const names = [null], ids = new Map(), clauses = [], keys = new Map()
  function atom(i, j, t) {
    const a = 8*i+j, b = t, code = a*10000000+b
    if (!ids.has(code)) {
      ids.set(code, names.length)
      names.push(code)
    }
    return ids.get(code)
  }
  function add(key, ...lits) {
    clauses.push(lits)
    keys.set(lits, key)
  }
  // The variables record X(-i,-j,t) relative to the tested row.
  for (let i = 0; i <= D; i++) for (let j = 0; j <= D; j++) {
    const colour = r * 3**i * 2**j % 5
    for (let t = 0; t <= W; t++) {
      const key = ((8*i+j)*64+t)*8, x = atom(i,j,t)
      const opts = [atom(i,j,t+u),atom(i,j,t+5-u)]
      if (t%2 === 0) opts.push(atom(i+1,j,t/2))
      if (t%3 === 0) opts.push(atom(i,j+1,t/3))
      add(key+6,x,...opts)
      add(key+2,-x,-opts[0])
      add(key+3,-x,-opts[1])
      if (t%2 === 0) add(key+4,-x,-atom(i+1,j,t/2))
      if (t%3 === 0) add(key+5,-x,-atom(i,j+1,t/3))
      if (t%5 === colour) add(key+1,-x)
    }
  }
  // The opposite of the claimed ten-bit head.
  add(7,...Array.from({length:10},(_,t) =>
    ([u,5-u].includes((t+5-r)%5) ? -1 : 1) * atom(0,0,t)))
  const core = search({names,clauses})
  const earlier = new Map()
  const hints = core.proof.map(({id,clause,deps},index) => {
    const xs = clause.map(x => 2*names[Math.abs(x)]+(x<0 ? 1 : 0))
    const rs = deps.map(k => {
      if (core.original.has(k)) return keys.get(core.original.get(k))
      if (!earlier.has(k)) throw Error('Missing deduction '+k)
      return (index-1-earlier.get(k))*8
    })
    earlier.set(id,index)
    return '(['+xs.join(',')+'],['+rs.join(',')+'])'
  })
  return { text: hints.join(',\n   '), steps:hints.length, cost:core.cost, base:core.clauses.length }
}

const cases = [[1,1,4,20],[1,2,4,20],[1,3,5,36],[1,4,4,31],
  [2,1,4,23],[2,2,4,20],[2,3,5,20],[2,4,4,20]]
const lines = ['import IMark.Research.InversePaletteCheck', '', '/-!',
  '# Nonzero phase heads for the two starred games', '',
  'The finite deductions are rebuilt by scripts/reproduce-inverse-palette.mjs.',
  'Each initial clause and all proof steps are checked in the Lean kernel.',
  '-/', '', 'namespace IMark.Long.Inverse.Quiet.Palette.Check', '',
  'open ResidueHits', '', 'set_option maxRecDepth 8192', 'set_option maxHeartbeats 6000000', '']
for (const [u,r,D,W] of cases) {
  const v=5-u, tag='head'+u+v+'_'+r
  const {text,steps,cost,base} = proof(u,r,D,W)
  if (args[0] === '--stats') console.log(tag, {D,W,base,steps,cost})
  lines.push('private def '+tag+'Data : List Step :=','  ['+text+']','',
    'theorem '+tag+' : Head '+u+' '+v+' '+r+' :=',
    '  sound (data := '+tag+'Data) (.in'+(u===1?'l':'r')+' ⟨rfl,rfl⟩) (by decide +kernel)', '')
}
lines.push('end IMark.Long.Inverse.Quiet.Palette.Check','')
const source = lines.join('\n')
if (args[0] === '--stdout') process.stdout.write(source)
if (!args.length) {
  const path = 'IMark/Research/InversePaletteData.lean'
  if (readFileSync(path,'utf8').replaceAll('\r\n','\n').trimEnd() !== source.trimEnd())
    throw Error('Certificate mismatch for '+path)
  console.log('All eight certificates match.')
}
