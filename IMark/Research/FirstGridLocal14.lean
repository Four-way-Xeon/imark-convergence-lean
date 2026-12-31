import IMark.Research.FirstGridCommon

/-!
# Three local obstructions for subtractions 1 and 4

Every clause is either a row hypothesis or one instance of the zero
recurrence or move exclusions in `Later`. A SAT search selected the
instances. Lean checks each implication for every integer parameter k.
-/

namespace IMark.Long.FirstGrid14

open Later

abbrev Z := FirstGrid.Z 1 4
abbrev DenseAt := FirstGrid.DenseAt 1 4
abbrev DryAt := FirstGrid.DryAt 1 4
abbrev Dense := DenseAt 0
abbrev Dry := DryAt 0

private abbrev NearDense := FirstGrid.NearDense 1 4
private abbrev NearDry := FirstGrid.NearDry 1 4

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem denseThird (k : Nat)
    (d1 : NearDense k 36 2 100) (d3 : NearDense k 12 2 33) : False := by
  have := d3 14 (by decide)
  have := d3 24 (by decide)
  have := d3 34 (by decide)
  have := d1 57 (by decide)
  have := d1 87 (by decide)
  have := d1 102 (by decide)
  have := d1 117 (by decide)
  have := Later.r1 1 4 k 6 11 (by decide)
  have := Later.r1 1 4 k 6 13 (by decide)
  have := Later.r1 1 4 k 6 19 (by decide)
  have := Later.r1 1 4 k 18 31 (by decide)
  have := Later.r1 1 4 k 18 61 (by decide)
  have := Later.r2 1 4 k 12 28 (by decide)
  have := Later.r1 1 4 k 12 29 (by decide)
  have := Later.r2 1 4 k 12 34 (by decide)
  have := Later.r1 1 4 k 12 35 (by decide)
  have := Later.r1 1 4 k 36 61 (by decide)
  have := Later.r1 1 4 k 36 91 (by decide)
  have := Later.r1 1 4 k 36 95 (by decide)
  have := Later.r1 1 4 k 36 103 (by decide)
  have := Later.r1 1 4 k 36 121 (by decide)
  have := Later.su 1 4 k 6 9 (by decide)
  have := Later.sv 1 4 k 6 11 (by decide)
  have := Later.su 1 4 k 6 14 (by decide)
  have := Later.sv 1 4 k 6 13 (by decide)
  have := Later.su 1 4 k 6 17 (by decide)
  have := Later.d3 1 4 k 6 9 (by decide)
  have := Later.d3 1 4 k 6 19 (by decide)
  have := Later.d2 1 4 k 6 7 (by decide)
  have := Later.d2 1 4 k 6 12 (by decide)
  have := Later.su 1 4 k 12 24 (by decide)
  have := Later.sv 1 4 k 12 24 (by decide)
  have := Later.su 1 4 k 12 28 (by decide)
  have := Later.su 1 4 k 12 29 (by decide)
  have := Later.sv 1 4 k 12 27 (by decide)
  have := Later.sv 1 4 k 12 29 (by decide)
  have := Later.sv 1 4 k 12 35 (by decide)
  have := Later.d3 1 4 k 12 19 (by decide)
  have := Later.d2 1 4 k 18 30 (by decide)
  have := Later.su 1 4 k 36 61 (by decide)
  have := Later.d2 1 4 k 18 31 (by decide)
  have := Later.d3 1 4 k 12 29 (by decide)
  have := Later.su 1 4 k 36 91 (by decide)
  have := Later.sv 1 4 k 36 90 (by decide)
  have := Later.sv 1 4 k 36 95 (by decide)
  have := Later.d3 1 4 k 12 34 (by decide)
  have := Later.sv 1 4 k 36 103 (by decide)
  have := Later.d3 1 4 k 12 39 (by decide)
  have := Later.d2 1 4 k 18 60 (by decide)
  have := Later.su 1 4 k 36 121 (by decide)
  have := Later.d2 1 4 k 18 61 (by decide)
  grind only

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem denseHalf (k : Nat)
    (d1 : NearDense k 72 2 100) (d2 : NearDense k 36 2 50)
    (g3 : NearDry k 24 2 33) : False := by
  have := d2 27 (by decide)
  have := d2 37 (by decide)
  have := d2 42 (by decide)
  have := d2 57 (by decide)
  have := d1 79 (by decide)
  have := d1 89 (by decide)
  have := d1 94 (by decide)
  have := g3 28 (by decide)
  have := Later.r1 1 4 k 18 19 (by decide)
  have := Later.r3 1 4 k 18 21 (by decide)
  have := Later.r1 1 4 k 18 31 (by decide)
  have := Later.r2 1 4 k 12 10 (by decide)
  have := Later.r1 1 4 k 12 11 (by decide)
  have := Later.r1 1 4 k 12 13 (by decide)
  have := Later.r1 1 4 k 12 17 (by decide)
  have := Later.r1 1 4 k 12 19 (by decide)
  have := Later.r2 1 4 k 36 28 (by decide)
  have := Later.r1 1 4 k 36 29 (by decide)
  have := Later.r1 1 4 k 36 31 (by decide)
  have := Later.r1 1 4 k 36 35 (by decide)
  have := Later.r2 1 4 k 36 40 (by decide)
  have := Later.r1 1 4 k 36 41 (by decide)
  have := Later.r1 1 4 k 36 43 (by decide)
  have := Later.r2 1 4 k 36 44 (by decide)
  have := Later.r2 1 4 k 36 46 (by decide)
  have := Later.r1 1 4 k 36 47 (by decide)
  have := Later.r1 1 4 k 36 61 (by decide)
  have := Later.r1 1 4 k 24 25 (by decide)
  have := Later.r2 1 4 k 24 26 (by decide)
  have := Later.r2 1 4 k 24 28 (by decide)
  have := Later.r6 1 4 k 72 78 (by decide)
  have := Later.r2 1 4 k 72 82 (by decide)
  have := Later.r1 1 4 k 72 85 (by decide)
  have := Later.r3 1 4 k 72 87 (by decide)
  have := Later.r2 1 4 k 72 88 (by decide)
  have := Later.r1 1 4 k 72 95 (by decide)
  have := Later.d3 1 4 k 6 5 (by decide)
  have := Later.sv 1 4 k 18 14 (by decide)
  have := Later.su 1 4 k 18 19 (by decide)
  have := Later.sv 1 4 k 18 18 (by decide)
  have := Later.su 1 4 k 18 21 (by decide)
  have := Later.sv 1 4 k 18 23 (by decide)
  have := Later.su 1 4 k 12 6 (by decide)
  have := Later.su 1 4 k 12 11 (by decide)
  have := Later.sv 1 4 k 12 10 (by decide)
  have := Later.d2 1 4 k 6 7 (by decide)
  have := Later.su 1 4 k 12 14 (by decide)
  have := Later.sv 1 4 k 12 12 (by decide)
  have := Later.su 1 4 k 12 17 (by decide)
  have := Later.su 1 4 k 36 24 (by decide)
  have := Later.d3 1 4 k 12 9 (by decide)
  have := Later.su 1 4 k 36 29 (by decide)
  have := Later.d2 1 4 k 18 15 (by decide)
  have := Later.sv 1 4 k 36 27 (by decide)
  have := Later.sv 1 4 k 36 28 (by decide)
  have := Later.su 1 4 k 36 31 (by decide)
  have := Later.sv 1 4 k 36 30 (by decide)
  have := Later.d2 1 4 k 18 17 (by decide)
  have := Later.su 1 4 k 36 36 (by decide)
  have := Later.sv 1 4 k 36 35 (by decide)
  have := Later.d3 1 4 k 12 13 (by decide)
  have := Later.su 1 4 k 36 39 (by decide)
  have := Later.sv 1 4 k 36 37 (by decide)
  have := Later.su 1 4 k 36 41 (by decide)
  have := Later.d3 1 4 k 12 14 (by decide)
  have := Later.su 1 4 k 36 42 (by decide)
  have := Later.sv 1 4 k 36 40 (by decide)
  have := Later.su 1 4 k 36 44 (by decide)
  have := Later.sv 1 4 k 36 42 (by decide)
  have := Later.sv 1 4 k 36 43 (by decide)
  have := Later.su 1 4 k 36 46 (by decide)
  have := Later.d3 1 4 k 12 19 (by decide)
  have := Later.d2 1 4 k 18 30 (by decide)
  have := Later.su 1 4 k 36 61 (by decide)
  have := Later.d2 1 4 k 18 31 (by decide)
  have := Later.su 1 4 k 24 21 (by decide)
  have := Later.d2 1 4 k 12 12 (by decide)
  have := Later.d2 1 4 k 12 13 (by decide)
  have := Later.su 1 4 k 24 26 (by decide)
  have := Later.sv 1 4 k 24 25 (by decide)
  have := Later.d2 1 4 k 36 37 (by decide)
  have := Later.d2 1 4 k 36 39 (by decide)
  have := Later.su 1 4 k 72 78 (by decide)
  have := Later.sv 1 4 k 72 77 (by decide)
  have := Later.d3 1 4 k 24 27 (by decide)
  have := Later.su 1 4 k 72 83 (by decide)
  have := Later.d2 1 4 k 36 42 (by decide)
  have := Later.sv 1 4 k 72 82 (by decide)
  have := Later.sv 1 4 k 72 85 (by decide)
  have := Later.su 1 4 k 72 88 (by decide)
  have := Later.sv 1 4 k 72 87 (by decide)
  have := Later.d2 1 4 k 36 47 (by decide)
  have := Later.sv 1 4 k 72 95 (by decide)
  grind only

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem forbidden (k : Nat)
    (g1 : NearDry k 1296 1 500) (d2 : NearDense k 648 1 250)
    (g3 : NearDry k 432 1 166) (g4 : NearDry k 324 1 125)
    (g6 : NearDry k 216 1 83) (g8 : NearDry k 162 1 62)
    (d9 : NearDense k 144 1 55) (d12 : NearDense k 108 1 41)
    (g18 : NearDry k 72 1 27) (g24 : NearDry k 54 1 20)
    (g36 : NearDry k 36 1 13) (d54 : NearDense k 24 1 9) : False := by
  have := d12 123 (by decide)
  have := d54 29 (by decide)
  have := d2 753 (by decide)
  have := d2 833 (by decide)
  have := d2 838 (by decide)
  have := d9 159 (by decide)
  have := d9 179 (by decide)
  have := g24 64 (by decide)
  have := g24 69 (by decide)
  have := g8 182 (by decide)
  have := g36 41 (by decide)
  have := g36 46 (by decide)
  have := g4 364 (by decide)
  have := g4 374 (by decide)
  have := g4 379 (by decide)
  have := g18 82 (by decide)
  have := g18 87 (by decide)
  have := g18 92 (by decide)
  have := g18 97 (by decide)
  have := g6 231 (by decide)
  have := g6 251 (by decide)
  have := g6 281 (by decide)
  have := g3 502 (by decide)
  have := g3 507 (by decide)
  have := g3 512 (by decide)
  have := g3 547 (by decide)
  have := g3 562 (by decide)
  have := g1 1491 (by decide)
  have := g1 1496 (by decide)
  have := g1 1521 (by decide)
  have := g1 1531 (by decide)
  have := g1 1656 (by decide)
  have := g1 1681 (by decide)
  have := Later.r1 1 4 k 108 125 (by decide)
  have := Later.r2 1 4 k 108 128 (by decide)
  have := Later.r1 1 4 k 108 133 (by decide)
  have := Later.r6 1 4 k 108 138 (by decide)
  have := Later.r2 1 4 k 324 364 (by decide)
  have := Later.r1 1 4 k 324 365 (by decide)
  have := Later.r1 1 4 k 324 367 (by decide)
  have := Later.r6 1 4 k 324 372 (by decide)
  have := Later.r3 1 4 k 324 375 (by decide)
  have := Later.r1 1 4 k 324 377 (by decide)
  have := Later.r2 1 4 k 324 380 (by decide)
  have := Later.r1 1 4 k 24 31 (by decide)
  have := Later.r2 1 4 k 72 82 (by decide)
  have := Later.r1 1 4 k 72 83 (by decide)
  have := Later.r1 1 4 k 72 85 (by decide)
  have := Later.r1 1 4 k 72 91 (by decide)
  have := Later.r1 1 4 k 72 95 (by decide)
  have := Later.r1 1 4 k 72 97 (by decide)
  have := Later.r1 1 4 k 216 235 (by decide)
  have := Later.r3 1 4 k 216 243 (by decide)
  have := Later.r2 1 4 k 216 248 (by decide)
  have := Later.r1 1 4 k 216 251 (by decide)
  have := Later.r6 1 4 k 216 252 (by decide)
  have := Later.r2 1 4 k 216 254 (by decide)
  have := Later.r1 1 4 k 216 277 (by decide)
  have := Later.r3 1 4 k 216 279 (by decide)
  have := Later.r1 1 4 k 648 751 (by decide)
  have := Later.r2 1 4 k 648 752 (by decide)
  have := Later.r6 1 4 k 648 756 (by decide)
  have := Later.r1 1 4 k 648 757 (by decide)
  have := Later.r1 1 4 k 648 761 (by decide)
  have := Later.r1 1 4 k 648 835 (by decide)
  have := Later.r1 1 4 k 648 839 (by decide)
  have := Later.r1 1 4 k 144 167 (by decide)
  have := Later.r2 1 4 k 144 184 (by decide)
  have := Later.r6 1 4 k 144 186 (by decide)
  have := Later.r2 1 4 k 432 502 (by decide)
  have := Later.r1 1 4 k 432 503 (by decide)
  have := Later.r1 1 4 k 432 505 (by decide)
  have := Later.r6 1 4 k 432 510 (by decide)
  have := Later.r2 1 4 k 432 512 (by decide)
  have := Later.r1 1 4 k 432 551 (by decide)
  have := Later.r3 1 4 k 432 555 (by decide)
  have := Later.r2 1 4 k 432 556 (by decide)
  have := Later.r1 1 4 k 432 559 (by decide)
  have := Later.r2 1 4 k 432 560 (by decide)
  have := Later.r2 1 4 k 432 562 (by decide)
  have := Later.r1 1 4 k 1296 1495 (by decide)
  have := Later.r6 1 4 k 1296 1500 (by decide)
  have := Later.r3 1 4 k 1296 1503 (by decide)
  have := Later.r2 1 4 k 1296 1508 (by decide)
  have := Later.r1 1 4 k 1296 1513 (by decide)
  have := Later.r3 1 4 k 1296 1521 (by decide)
  have := Later.r1 1 4 k 1296 1523 (by decide)
  have := Later.r1 1 4 k 1296 1531 (by decide)
  have := Later.r1 1 4 k 1296 1657 (by decide)
  have := Later.r6 1 4 k 1296 1662 (by decide)
  have := Later.r1 1 4 k 1296 1667 (by decide)
  have := Later.r2 1 4 k 1296 1672 (by decide)
  have := Later.r6 1 4 k 1296 1674 (by decide)
  have := Later.r1 1 4 k 1296 1679 (by decide)
  have := Later.r1 1 4 k 1296 1681 (by decide)
  have := Later.sv 1 4 k 162 186 (by decide)
  have := Later.su 1 4 k 108 123 (by decide)
  have := Later.su 1 4 k 108 125 (by decide)
  have := Later.sv 1 4 k 108 123 (by decide)
  have := Later.sv 1 4 k 108 124 (by decide)
  have := Later.su 1 4 k 108 127 (by decide)
  have := Later.su 1 4 k 108 128 (by decide)
  have := Later.sv 1 4 k 108 128 (by decide)
  have := Later.su 1 4 k 108 133 (by decide)
  have := Later.sv 1 4 k 108 133 (by decide)
  have := Later.su 1 4 k 324 360 (by decide)
  have := Later.d3 1 4 k 108 121 (by decide)
  have := Later.su 1 4 k 324 365 (by decide)
  have := Later.su 1 4 k 324 367 (by decide)
  have := Later.sv 1 4 k 324 367 (by decide)
  have := Later.su 1 4 k 324 372 (by decide)
  have := Later.su 1 4 k 324 375 (by decide)
  have := Later.su 1 4 k 324 377 (by decide)
  have := Later.su 1 4 k 24 29 (by decide)
  have := Later.sv 1 4 k 24 30 (by decide)
  have := Later.su 1 4 k 72 78 (by decide)
  have := Later.d3 1 4 k 24 27 (by decide)
  have := Later.su 1 4 k 72 83 (by decide)
  have := Later.d3 1 4 k 24 31 (by decide)
  have := Later.sv 1 4 k 72 90 (by decide)
  have := Later.su 1 4 k 72 95 (by decide)
  have := Later.d3 1 4 k 72 78 (by decide)
  have := Later.sv 1 4 k 216 235 (by decide)
  have := Later.d2 1 4 k 108 121 (by decide)
  have := Later.su 1 4 k 216 243 (by decide)
  have := Later.sv 1 4 k 216 243 (by decide)
  have := Later.su 1 4 k 216 247 (by decide)
  have := Later.d2 1 4 k 108 125 (by decide)
  have := Later.sv 1 4 k 216 248 (by decide)
  have := Later.su 1 4 k 216 252 (by decide)
  have := Later.d3 1 4 k 72 85 (by decide)
  have := Later.d2 1 4 k 108 128 (by decide)
  have := Later.d3 1 4 k 72 91 (by decide)
  have := Later.d2 1 4 k 108 138 (by decide)
  have := Later.su 1 4 k 216 277 (by decide)
  have := Later.su 1 4 k 216 279 (by decide)
  have := Later.su 1 4 k 648 747 (by decide)
  have := Later.d3 1 4 k 216 250 (by decide)
  have := Later.su 1 4 k 648 752 (by decide)
  have := Later.su 1 4 k 648 753 (by decide)
  have := Later.sv 1 4 k 648 751 (by decide)
  have := Later.sv 1 4 k 648 753 (by decide)
  have := Later.su 1 4 k 648 757 (by decide)
  have := Later.sv 1 4 k 648 756 (by decide)
  have := Later.d2 1 4 k 324 380 (by decide)
  have := Later.d3 1 4 k 216 277 (by decide)
  have := Later.su 1 4 k 648 835 (by decide)
  have := Later.sv 1 4 k 648 833 (by decide)
  have := Later.sv 1 4 k 648 834 (by decide)
  have := Later.su 1 4 k 648 837 (by decide)
  have := Later.sv 1 4 k 648 839 (by decide)
  have := Later.d2 1 4 k 24 31 (by decide)
  have := Later.sv 1 4 k 144 159 (by decide)
  have := Later.su 1 4 k 144 163 (by decide)
  have := Later.d2 1 4 k 72 83 (by decide)
  have := Later.d2 1 4 k 72 85 (by decide)
  have := Later.su 1 4 k 144 179 (by decide)
  have := Later.d2 1 4 k 72 91 (by decide)
  have := Later.sv 1 4 k 144 179 (by decide)
  have := Later.su 1 4 k 144 184 (by decide)
  have := Later.su 1 4 k 432 498 (by decide)
  have := Later.d2 1 4 k 216 250 (by decide)
  have := Later.d3 1 4 k 144 167 (by decide)
  have := Later.su 1 4 k 432 503 (by decide)
  have := Later.su 1 4 k 432 505 (by decide)
  have := Later.d2 1 4 k 216 254 (by decide)
  have := Later.sv 1 4 k 432 505 (by decide)
  have := Later.su 1 4 k 432 510 (by decide)
  have := Later.d2 1 4 k 216 275 (by decide)
  have := Later.d3 1 4 k 144 184 (by decide)
  have := Later.d2 1 4 k 216 277 (by decide)
  have := Later.sv 1 4 k 432 551 (by decide)
  have := Later.su 1 4 k 432 555 (by decide)
  have := Later.d3 1 4 k 144 186 (by decide)
  have := Later.sv 1 4 k 432 555 (by decide)
  have := Later.su 1 4 k 432 560 (by decide)
  have := Later.d3 1 4 k 432 498 (by decide)
  have := Later.sv 1 4 k 1296 1495 (by decide)
  have := Later.d2 1 4 k 648 751 (by decide)
  have := Later.sv 1 4 k 1296 1500 (by decide)
  have := Later.sv 1 4 k 1296 1503 (by decide)
  have := Later.d3 1 4 k 432 503 (by decide)
  have := Later.sv 1 4 k 1296 1508 (by decide)
  have := Later.d2 1 4 k 648 756 (by decide)
  have := Later.sv 1 4 k 1296 1513 (by decide)
  have := Later.su 1 4 k 1296 1519 (by decide)
  have := Later.d2 1 4 k 648 761 (by decide)
  have := Later.sv 1 4 k 1296 1523 (by decide)
  have := Later.d3 1 4 k 432 510 (by decide)
  have := Later.d3 1 4 k 432 551 (by decide)
  have := Later.su 1 4 k 1296 1657 (by decide)
  have := Later.sv 1 4 k 1296 1657 (by decide)
  have := Later.su 1 4 k 1296 1662 (by decide)
  have := Later.sv 1 4 k 1296 1662 (by decide)
  have := Later.d3 1 4 k 432 556 (by decide)
  have := Later.d2 1 4 k 648 835 (by decide)
  have := Later.sv 1 4 k 1296 1667 (by decide)
  have := Later.su 1 4 k 1296 1672 (by decide)
  have := Later.su 1 4 k 1296 1674 (by decide)
  have := Later.d3 1 4 k 432 559 (by decide)
  have := Later.sv 1 4 k 1296 1674 (by decide)
  have := Later.su 1 4 k 1296 1679 (by decide)
  -- Explicit splits leave only unit propagation in each branch.
  by_cases P 1 4 k 108 128
  · by_cases P 1 4 k 144 184
    · by_cases P 1 4 k 24 30
      · grind (branches := 0) only
      · by_cases P 1 4 k 648 757
        · grind (branches := 0) only
        · by_cases P 1 4 k 144 163
          · grind (branches := 0) only
          · by_cases P 1 4 k 648 837
            · grind (branches := 0) only
            · by_cases P 1 4 k 216 277
              · by_cases P 1 4 k 648 835
                · by_cases P 1 4 k 72 91
                  · by_cases P 1 4 k 72 81
                    · by_cases P 1 4 k 216 279
                      · by_cases P 1 4 k 432 551 <;> grind (branches := 0) only
                      · grind (branches := 0) only
                    · by_cases P 1 4 k 648 753
                      · by_cases P 1 4 k 108 125
                        · grind (branches := 0) only
                        · by_cases P 1 4 k 324 372
                          · by_cases P 1 4 k 324 380
                            · grind (branches := 0) only
                            · by_cases P 1 4 k 648 751 <;> grind (branches := 0) only
                          · grind (branches := 0) only
                      · grind (branches := 0) only
                  · by_cases P 1 4 k 648 753
                    · by_cases P 1 4 k 108 125
                      · grind (branches := 0) only
                      · by_cases P 1 4 k 324 372
                        · by_cases P 1 4 k 324 380
                          · grind (branches := 0) only
                          · by_cases P 1 4 k 648 751 <;> grind (branches := 0) only
                        · grind (branches := 0) only
                    · grind (branches := 0) only
                · grind (branches := 0) only
              · by_cases P 1 4 k 648 753
                · by_cases P 1 4 k 108 125
                  · grind (branches := 0) only
                  · by_cases P 1 4 k 324 372
                    · by_cases P 1 4 k 324 380
                      · grind (branches := 0) only
                      · by_cases P 1 4 k 648 751 <;> grind (branches := 0) only
                    · grind (branches := 0) only
                · grind (branches := 0) only
    · grind (branches := 0) only
  · grind (branches := 0) only

variable {q A B d : Nat}

/-- A dense row and its third cannot both persist on a long interval. -/
theorem DenseAt.not_third (h : DenseAt q A B d) (hd : 0 < d)
    (hw : A+d*420 ≤ B) (t : DenseAt q A B (d*3)) : False := by
  obtain ⟨k,w⟩ := FirstGrid.window (M := 36) (R := 102) (p := 2) q hd (by decide) hw
  have h₁ : DenseAt q A B (d*1) := by simpa using h
  exact denseThird k (h₁.near w (by decide)) (t.near w (by decide))

/-- If the third is dry, the row and its half cannot both be dense. -/
theorem DenseAt.not_half (h : DenseAt q A B d) (hd : 0 < d)
    (hw : A+d*636 ≤ B) (a : DenseAt q A B (d*2)) (b : DryAt q A B (d*3)) : False := by
  obtain ⟨k,w⟩ := FirstGrid.window (M := 72) (R := 102) (p := 2) q hd (by decide) hw
  have h₁ : DenseAt q A B (d*1) := by simpa using h
  exact denseHalf k (h₁.near w (by decide)) (a.near w (by decide)) (b.near w (by decide))

/-- The forbidden configuration consists of five dense and eight dry rows. -/
theorem forbidden_at (hd : 0 < d) (hw : A+d*17280 ≤ B)
    (g1 : DryAt q A B (d*1)) (d2 : DenseAt q A B (d*2)) (g3 : DryAt q A B (d*3))
    (g4 : DryAt q A B (d*4)) (g6 : DryAt q A B (d*6)) (g8 : DryAt q A B (d*8))
    (d9 : DenseAt q A B (d*9)) (d12 : DenseAt q A B (d*12)) (_d16 : DenseAt q A B (d*16))
    (g18 : DryAt q A B (d*18)) (g24 : DryAt q A B (d*24)) (g36 : DryAt q A B (d*36))
    (d54 : DenseAt q A B (d*54)) : False := by
  obtain ⟨k,w⟩ := FirstGrid.window (M := 1296) (R := 5400) (p := 1) q hd (by decide) hw
  exact forbidden k
    (g1.near w (by decide)) (d2.near w (by decide)) (g3.near w (by decide))
    (g4.near w (by decide)) (g6.near w (by decide)) (g8.near w (by decide))
    (d9.near w (by decide)) (d12.near w (by decide))
    (g18.near w (by decide)) (g24.near w (by decide)) (g36.near w (by decide))
    (d54.near w (by decide))

theorem rules : FirstGrid.Rules 1 4 := by
  refine ⟨Or.inl ⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro q A B d h hd hw
    exact DenseAt.not_third h hd (Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left d (by decide : 420 ≤ 1000)) A) hw)
  · intro q A B d h hd hw
    exact DenseAt.not_half h hd (Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left d (by decide : 636 ≤ 1000)) A) hw)
  · exact forbidden_at

end IMark.Long.FirstGrid14
