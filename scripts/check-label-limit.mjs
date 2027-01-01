// Finite tests in RayRead14.lean and RaySample23.lean.
// Node.js 22+, no dependencies. Read-only, using only the game rules.
import assert from 'node:assert/strict'

const help = [
  'node scripts/check-label-limit.mjs [max-label [14|23|both]]',
  'node scripts/check-label-limit.mjs --self-test',
  'The default maximum label is 1000. The default selection is both.',
  'A rejection excludes only catalogues with every label at most the given bound.',
  'The computation builds the true prefix as needed, with one bit per heap.',
  'Larger bounds can require substantial time and memory.'
].join('\n')

// Only the zero indicators are needed. The chunks avoid allocating
// the entire worst-case window before checking its first centre.
function outcomes(u) {
  const v = 5-u
  const width = 2**20
  const chunks = []
  const get = n =>
    (chunks[Math.floor(n/width)][(n & (width-1)) >>> 5] >>> (n & 31)) & 1
  let next = 0
  return function zero(n) {
    while (next <= n) {
      const x = next++
      if ((x & (width-1)) === 0) chunks.push(new Uint32Array(width/32))
      if (x > 0 && ((x >= u && get(x-u)) || (x >= v && get(x-v)) ||
          (x%2 === 0 && get(x/2)) || (x%3 === 0 && get(x/3)))) continue
      chunks[chunks.length-1][(x & (width-1)) >>> 5] |= 1 << (x & 31)
    }
    return get(n) === 1
  }
}

function bounds(u, m) {
  const first = u === 1
  const n = first ? (45n*m+1n)/2n : 90n*m
  const b = n+200n
  const end = first ? 108n*(n-1n)+525n : 24n*(n-1n)+665n
  const min = first ? 669n : 953n
  const h = (first ? 6n : 70n)*b
  const scale = first ? 5n : 10n
  if (end+5n > BigInt(Number.MAX_SAFE_INTEGER) ||
      3n*h*scale > BigInt(Number.MAX_SAFE_INTEGER)) {
    throw new RangeError('The selected window exceeds the exact integer range of this script.')
  }
  return {
    from: Number(n), end: Number(end > min ? end : min),
    h: Number(h), scale: Number(scale), offset: first ? 2 : 1
  }
}

function inspect(u, limit, zero) {
  const { from, end, h, scale, offset } = bounds(u, limit)
  const base = { game: u === 1 ? '14' : '23', maxLabel: limit.toString() }
  for (let x = 5*Math.ceil(from/5); x <= end; x += 5) {
    if (zero(x)) return { ...base, matches: false, losingCentre: x }
  }
  const labels = []
  for (let n = h; n < 3*h; n++) {
    if (u === 1 && n%2 === 0) continue
    const x = scale*n-offset
    if (!zero(x)) continue
    let r = n
    while (r%3 === 0) r /= 3
    if (BigInt(r) > limit) {
      return { ...base, matches: false, largerLabel: r, losingHeap: x }
    }
    labels.push(r)
  }
  labels.sort((a,b) => a-b)
  return { ...base, matches: true, labels }
}

function test() {
  for (const u of [1,2]) {
    const bit = outcomes(u)
    const reference = new Uint8Array(2**20+64)
    reference[0] = 1
    for (let x = 1; x < reference.length; x++) {
      const followers = [x-u, x-(5-u)]
      if (x%2 === 0) followers.push(x/2)
      if (x%3 === 0) followers.push(x/3)
      reference[x] = followers.every(y => y < 0 || !reference[y]) ? 1 : 0
    }
    assert.equal(bit(reference.length-1), !!reference.at(-1))
    for (let x = 0; x < reference.length; x++) assert.equal(bit(x), !!reference[x])
    assert.equal(inspect(u, 0n, bit).losingCentre, 0)
    // Artificial readouts exercise both branches of the bounded label scan.
    const labels = u === 1 ? [1,5,7] : [1,5,8]
    const readout = x => {
      const s = u === 1 ? 5 : 10
      let r = (x+(u === 1 ? 2 : 1))/s
      if (!Number.isInteger(r)) return false
      while (r%3 === 0) r /= 3
      return labels.includes(r)
    }
    assert.deepEqual(inspect(u, 9n, readout).labels, labels)
    assert(labels.includes(inspect(u, 4n, readout).largerLabel))
  }
  console.log('Prefix recurrence and label scans verified.')
}

const args = process.argv.slice(2)
if (args.length === 1 && args[0] === '--help') console.log(help)
else if (args.length === 1 && args[0] === '--self-test') test()
else if (args.length > 2 || !/^[0-9]+$/.test(args[0] ?? '1000') ||
    !['14','23','both'].includes(args[1] ?? 'both')) {
  console.error(help)
  process.exitCode = 2
} else {
  const limit = BigInt(args[0] ?? '1000')
  for (const u of [1,2]) {
    if (args[1] && args[1] !== 'both' && args[1] !== (u === 1 ? '14' : '23')) continue
    console.log(JSON.stringify(inspect(u, limit, outcomes(u))))
  }
}
