// From the project root run node scripts/replay-transfer-all.mjs with Node.js 22+.
// Read the committed Lean data and stop at the first failed assertion.
// Running any one of the ten files below also works independently.
import './replay-transfer-books.mjs'
import './replay-transfer-grids.mjs'
import './replay-transfer-history.mjs'
import './replay-transfer-twelve.mjs'
import './replay-transfer-shape.mjs'
import './replay-transfer-pair-test.mjs'
import './replay-transfer-single60.mjs'
import './replay-transfer-window.mjs'
import './replay-transfer-right20.mjs'
import './replay-transfer-right41.mjs'

console.log('All ten transfer checks passed.')
