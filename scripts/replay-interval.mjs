// Independent finite checks for IntervalAll. The game is always computed
// from heap zero. Prediction reads division followers from that true game.
import assert from "node:assert/strict";

function calculate(t, d, end, from = 0, seed, truth) {
  assert.ok(t < 30 && d >= 2);
  const out = new Uint8Array(end + 1);
  for (let n = from; n <= end; ++n) {
    if (seed && n < from + t - 1) {
      out[n] = seed(n);
      const degree = Math.min(n, t - 1) + Number(n > 0 && n % d === 0);
      assert.ok(out[n] <= degree);
      continue;
    }
    let seen = 0;
    for (let s = 1; s < t && s <= n; ++s) seen |= 1 << out[n - s];
    if (n && n % d === 0) seen |= 1 << (truth ?? out)[n / d];
    let value = 0;
    while (seen & (1 << value)) ++value;
    out[n] = value;
  }
  return out;
}

let exact = 0, blocks = 0, wrong = 0, other = 0;
for (let d = 2; d <= 128; ++d) {
  const a = d * (2 * d - 2);
  const last = a + 3 * d;
  const end = last + 4;
  const trueGame = calculate(2, d, end);
  const rows = [0, 1, 2].map(v => calculate(2, d, end, a, () => v, trueGame));
  assert.notEqual(rows[0][last], rows[1][last]);
  for (const row of rows)
    for (let n = last + 1; n <= end; ++n) assert.equal(row[n], trueGame[n]);
  ++exact;
}

for (let t = 3; t <= 12; ++t) {
  for (let k = 1; k <= 3; ++k) {
    const d = k * t + 1;
    const end = 120000;
    const values = calculate(t, d, end);
    let first = 0, alpha = d, beta = d * t;
    for (let i = 0; first <= end; ++i) {
      for (let n = first; n <= Math.min(end, beta); ++n) {
        let expected;
        if (n === alpha || n === beta) expected = t;
        else if (n < alpha) expected = (n - first) % t;
        else {
          const r = (n - alpha) % t;
          expected = r === 0 ? t - 1 : r === t - 1 ? 0 : r;
        }
        assert.equal(values[n], expected);
      }
      ++blocks;
      if (i >= 1 && alpha <= end) {
        const a = first + 2;
        const n = alpha - t;
        const row = calculate(t, d, n, a, () => 1, values);
        assert.equal(n - a + t + 3, d ** i * (d + 1 - t));
        assert.equal(values[n], 1);
        assert.equal(row[n], 0);
        ++wrong;
      }
      first = beta + 1;
      alpha = d * (alpha + 1);
      beta = d * first;
    }
  }
  for (let d = 2; d <= 32; ++d) {
    if (d % t === 1) continue;
    const a = (d + 1) * d * t;
    const end = a + 100 * t;
    const r = d % t === 2 ? 0 : 2;
    const values = calculate(t, d, end);
    const row = calculate(t, d, end, a, n => Number(n % t !== r), values);
    for (let n = 0; n <= end; ++n) {
      assert.equal(values[n] === 0, n % t === Number(n >= d * t));
      if (n < a || n % t !== r) continue;
      assert.equal(row[n], 0);
      assert.notEqual(values[n], 0);
    }
    ++other;
  }
}
console.log({ unitSharpWitnesses: exact, generationsChecked: blocks,
  shiftedZeroWitnesses: wrong, missingResidueSamples: other });
