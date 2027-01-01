// Independent numerical check of the examples in RAY-SINGLE.md.
// No imported table or certificate. These finite checks only illustrate
// the all-divisor and all-height theorems in RayOneClass and RayOneExact.
import assert from "node:assert/strict";

function mex(x, y, z) {
  let v = 0;
  while (v === x || v === y || v === z) v++;
  return v;
}

function check(d, h) {
  const power = d ** h;
  const a = power - 2;
  const time = 2 * power + (power - d) / (d - 1) + 3;
  const end = a + time;
  assert.equal(d % 3, 1);
  assert.ok(h >= 3 && Number.isSafeInteger(end));
  assert.ok(a % d !== 0 && (a + 1) % d !== 0);

  const truth = new Uint8Array(end + 2);
  const quotient = n => n > 0 && n % d === 0 ? truth[n / d] : undefined;
  for (let n = 0; n <= end + 1; n++) {
    truth[n] = mex(n >= 2 ? truth[n - 2] : undefined,
      n >= 1 ? truth[n - 1] : undefined, quotient(n));
  }

  // Both initial heaps have two legal moves. Check all nine windows.
  const lastValues = new Set();
  let lastWrong = -1;
  for (let x = 0; x <= 2; x++) {
    for (let y = 0; y <= 2; y++) {
      let first = x;
      let second = y;
      for (let n = a + 2; n <= end + 1; n++) {
        const v = mex(first, second, quotient(n));
        if (n === end - 1 && x <= 1 && y <= 1) lastValues.add(v);
        if (v !== truth[n]) lastWrong = Math.max(lastWrong, n);
        if (n >= end) assert.equal(v, truth[n]);
        first = second;
        second = v;
      }
    }
  }
  assert.equal(lastWrong, end - 1);
  assert.deepEqual(lastValues, new Set([2, 3]));
  return { d, h, start: a, time, lastWrong, firstAgreement: end };
}

const rows = [];
for (const d of [4, 7, 10, 13, 16]) {
  for (let h = 3; h <= 6 && d ** h < 900000; h++) rows.push(check(d, h));
}
console.table(rows);
