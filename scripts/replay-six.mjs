// Full numerical replay for i-Mark({3,15},{2,3}).
// The three subtraction chains are independent once the division values
// are fixed. Each chain needs a five-symbol memory, so at most 5^5 states.
// This is a finite cross-check. The proofs for unbounded k are in Lean.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const cases = Array.from({ length: 5 }, (_, k) => 216 * 6 ** k)
const trueScore = new Uint8Array(54 * cases.at(-1) + 51)

function divisions(n) {
  if (!n) return 0
  let mask = 0
  if (n % 2 === 0) mask |= 1 << trueScore[n/2]
  if (n % 3 === 0) mask |= 1 << trueScore[n/3]
  return mask
}

function mex(mask) {
  let i = 0
  while ((mask >> i) & 1) i++
  return i
}

for (let n = 0; n < trueScore.length; n++) {
  let mask = divisions(n)
  if (n >= 3) mask |= 1 << trueScore[n-3]
  if (n >= 15) mask |= 1 << trueScore[n-15]
  trueScore[n] = mex(mask)
}

// Compare the entire 2566-bit base certificate with the recomputed scores.
let bits = 0n
for (let i = 0; i < 2566; i++) if (trueScore[i] === 0) bits |= 1n << BigInt(i)
const bands = readFileSync(new URL('../IMark/Research/SixWavesBands.lean', import.meta.url), 'utf8')
assert.equal(bands.match(/prefixBits := (0x[0-9a-f]+)/)?.[1], '0x' + bits.toString(16))

const step = Array.from({ length: 32 }, (_, gate) =>
  Uint16Array.from({ length: 3125 }, (_, state) => {
    const next = mex(gate | (1 << (state % 5)) | (1 << Math.floor(state/625)))
    return (state % 625) * 5 + next
  }))

function chain(a, r, z) {
  let states = []
  for (let code = 0; code < 3125; code++) {
    let ok = true
    let t = code
    for (let i = 4; i >= 0; i--) {
      const n = a + r + 3*i
      const max = 2 + Number(n % 2 === 0) + Number(n % 3 === 0)
      if (t % 5 > max) ok = false
      t = Math.floor(t / 5)
    }
    if (ok) states.push(code)
  }
  const seen = new Int32Array(3125)
  let ones = 781 // 11111 in base five
  let last = a+r+12
  let witnessed = 0
  let n = a+r+15
  const lastProbe = a + 30 + 18 * (z/3 - 1)
  while (states.length > 1 || (r === 0 && n <= lastProbe)) {
    assert.ok(n <= 54*z+50, 'predictions outlived the proved common frame')
    const row = step[divisions(n)]
    const out = []
    for (const state of states) {
      const next = row[state]
      if (seen[next] === n) continue
      seen[next] = n
      out.push(next)
      if (next % 5 !== trueScore[n]) last = n
    }
    states = out
    ones = row[ones]
    if (r === 0 && n >= a+30 && n <= lastProbe && (n-a-30) % 18 === 0) {
      assert.equal(trueScore[n], 0)
      assert.notEqual(ones % 5, 0)
      witnessed++
    }
    n += 3
  }
  assert.equal(states.length, 1)
  assert.equal(states[0], ones)
  assert.equal(witnessed, r === 0 ? z/3 : 0)
  let t = states[0]
  for (let i = 1; i <= 5; i++) {
    assert.equal(t % 5, trueScore[n-3*i])
    t = Math.floor(t/5)
  }
  return last-a+1
}

console.log('k  z  start  numberOfErrorsTested  lastTestedOffset  exactFullDelay')
for (const [k,z] of cases.entries()) {
  for (let m = z-39; m <= 2*z-15; m += 6) assert.equal(trueScore[3*m],0)
  for (let m = 2*z-9; m <= 4*z-9; m += 6) assert.notEqual(trueScore[3*m],0)
  const a = 27*z-21
  const F = Math.max(...[0,1,2].map(r => chain(a,r,z)))
  assert.ok(F > 6*z+12)
  assert.ok(a+F <= Math.max(11700,9*a+684))
  console.log(k,z,a,z/3,6*z+12,F)
}
