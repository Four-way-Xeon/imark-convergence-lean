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

// A legal seed may use any score between zero and the number of moves.
// Classify the 5^5 candidate histories once for each vector of upper bounds.
const seeds = new Map()
function initial(b) {
  const limits = Array.from({ length: 5 }, (_, i) => {
    const n = b + 3*i
    return Number(n >= 3) + Number(n >= 15)
      + Number(n > 0 && n % 2 === 0) + Number(n > 0 && n % 3 === 0)
  })
  const key = limits.join('')
  if (seeds.has(key)) return seeds.get(key)
  let states = [0]
  for (const limit of limits) {
    const extended = []
    for (const t of states) for (let d = 0; d <= limit; d++) extended.push(5*t+d)
    states = extended
  }
  seeds.set(key, states)
  return states
}

function chain(a, r, probe) {
  let states = initial(a+r)
  const seen = new Int32Array(3125)
  let ones = 781 // 11111 in base five, used only on the late test family
  // The last seed position is >= 12. Its legal guesses include both 0 and 1.
  let last = a+r+12
  let lastZero = last
  let witnessed = 0
  let n = a+r+15
  const lastProbe = probe && r === 0 ? a + 30 + 18 * (probe/3 - 1) : -1
  while (states.length > 1 || n <= lastProbe) {
    assert.ok(n < trueScore.length, 'prediction ran beyond the computed scores')
    const row = step[divisions(n)]
    const out = []
    for (const state of states) {
      const next = row[state]
      if (seen[next] === n) continue
      seen[next] = n
      out.push(next)
      if (next % 5 !== trueScore[n]) last = n
      if ((next % 5 === 0) !== (trueScore[n] === 0)) lastZero = n
    }
    states = out
    if (probe) ones = row[ones]
    if (n >= a+30 && n <= lastProbe && (n-a-30) % 18 === 0) {
      assert.equal(trueScore[n], 0)
      assert.notEqual(ones % 5, 0)
      witnessed++
    }
    n += 3
  }
  assert.equal(states.length, 1)
  if (probe) assert.equal(states[0], ones)
  assert.equal(witnessed, r === 0 ? probe/3 : 0)
  let t = states[0]
  for (let i = 1; i <= 5; i++) {
    assert.equal(t % 5, trueScore[n-3*i])
    t = Math.floor(t/5)
  }
  return { F: last-a+1, T: lastZero-a+1 }
}

function delays(a, probe = 0) {
  let F = 0
  let T = 0
  for (let r = 0; r < 3; r++) {
    const d = chain(a,r,probe)
    F = Math.max(F,d.F)
    T = Math.max(T,d.T)
  }
  assert.ok(T <= F && 2*F <= a+380)
  let b = a+146
  while (b % 6 === 0 && b > 864) b /= 6
  assert.equal(2*F === a+380, b === 864)
  assert.equal(2*T === a+380, b === 864)
  return { F, T }
}

const firstPeaks = []
for (let a = 0; a <= 7684; a++) {
  const { F, T } = delays(a)
  if (2*F === a+380) firstPeaks.push(a)
  for (const z of [36,216]) {
    if (24*z-146 <= a && a <= 36*z-300) {
      assert.equal(F,T)
      assert.equal(F+a,36*z-29)
    }
  }
}
assert.deepEqual(firstPeaks,[718,5038])
console.log('All 7685 early starts checked. Equality at', firstPeaks)
console.log('z | start | errors tested | last offset tested | F = T | peak start | peak delay')
for (const z of cases) {
  for (let m = z-39; m <= 2*z-15; m += 6) assert.equal(trueScore[3*m],0)
  for (let m = 2*z-9; m <= 4*z-9; m += 6) assert.notEqual(trueScore[3*m],0)
  const a = 27*z-21
  const { F, T } = delays(a,z)
  assert.equal(F,9*z-8)
  assert.equal(F,T)
  const peak = 24*z-146
  const high = delays(peak)
  assert.equal(high.T,12*z+117)
  assert.equal(high.F,high.T)
  const end = 36*z-(z >= 1296 ? 92 : 300)
  const right = delays(end)
  assert.equal(right.T+end,36*z-29)
  assert.equal(right.F,right.T)
  console.log(z,a,z/3,6*z+12,F,peak,high.F)
}
