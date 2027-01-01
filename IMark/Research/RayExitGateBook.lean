import IMark.Research.RayExitGateCheck

/-!
# Seventeen local obstructions to a last intrinsic exception

A step at heap a*k+b uses the tag convention of RayExitAdvance.
For a residue exclusion the secondary heap repeats the root.
-/

namespace IMark.Long.Rank.Phase14.Exit.Gate

open ResidueHits

private def atHeap (a b tag : Nat) := 8*(a*10000000+b)+tag

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def steps0 : List Step := [
  ([],[
    atHeap 30 42 7, 1, atHeap 30 41 3, atHeap 30 38 2, atHeap 30 40 7,
    9, atHeap 30 39 3, atHeap 30 36 2, atHeap 30 40 6, atHeap 15 21 2,
    atHeap 30 45 7, atHeap 30 43 6, atHeap 30 44 2, atHeap 30 45 6, atHeap 10 15 2,
    atHeap 30 42 6])]

theorem sevenTwo : Reject 30 7 30 35 true :=
  sound (data := steps0) (by decide +kernel)

private def steps1 : List Step := [
  ([],[
    9, atHeap 90 96 5, atHeap 90 88 7, atHeap 90 85 7, atHeap 90 89 6,
    atHeap 90 93 3, atHeap 90 97 6, atHeap 90 97 7])]

theorem sevenFive : Reject 30 7 30 32 true :=
  sound (data := steps1) (by decide +kernel)

private def steps2 : List Step := [
  ([],[
    atHeap 30 42 7, 1, atHeap 30 41 3, atHeap 30 38 2, atHeap 30 40 7,
    9, atHeap 30 34 3, atHeap 30 31 2, atHeap 30 35 6, atHeap 30 39 3,
    atHeap 30 36 2, atHeap 30 40 6, atHeap 15 21 2, atHeap 30 45 7, atHeap 30 43 6,
    atHeap 30 44 2, atHeap 30 45 6, atHeap 10 15 2, atHeap 30 42 6])]

theorem sevenSeven : Reject 30 7 30 30 true :=
  sound (data := steps2) (by decide +kernel)

private def steps3 : List Step := [
  ([],[
    atHeap 30 52 7, 1, atHeap 30 51 3, atHeap 30 48 2, atHeap 30 52 6,
    atHeap 30 50 7, 9, atHeap 30 49 3, atHeap 30 46 2, atHeap 30 50 6,
    atHeap 15 26 2])]

theorem seventeenTwo : Reject 30 17 30 45 true :=
  sound (data := steps3) (by decide +kernel)

private def steps4 : List Step := [
  ([],[
    9, atHeap 90 126 5, atHeap 90 118 7, atHeap 90 115 7, atHeap 90 119 6,
    atHeap 90 123 3, atHeap 90 127 6, atHeap 90 127 7])]

theorem seventeenFive : Reject 30 17 30 42 true :=
  sound (data := steps4) (by decide +kernel)

private def steps5 : List Step := [
  ([],[
    atHeap 60 88 7, atHeap 60 87 7, 1, atHeap 30 47 3, 9,
    atHeap 30 40 2, atHeap 30 43 6, atHeap 60 84 4, atHeap 30 44 3, atHeap 60 88 6])]

theorem seventeenSeven : Reject 30 17 30 40 true :=
  sound (data := steps5) (by decide +kernel)

private def steps6 : List Step := [
  ([],[
    atHeap 60 115 7, atHeap 60 112 7, 1, atHeap 30 58 2, atHeap 60 116 6,
    atHeap 60 117 2, atHeap 60 114 4, 9, atHeap 30 59 3, atHeap 60 118 6,
    atHeap 60 118 7])]

theorem twentySevenTwo : Reject 30 27 30 55 true :=
  sound (data := steps6) (by decide +kernel)

private def steps7 : List Step := [
  ([],[
    9, atHeap 90 156 5, atHeap 90 148 7, atHeap 90 145 7, atHeap 90 149 6,
    atHeap 90 153 3, atHeap 90 157 6, atHeap 90 157 7])]

theorem twentySevenFive : Reject 30 27 30 52 true :=
  sound (data := steps7) (by decide +kernel)

private def steps8 : List Step := [
  ([],[
    atHeap 60 118 7, atHeap 60 112 7, atHeap 60 108 7, 9, atHeap 30 54 3,
    atHeap 30 51 2, atHeap 30 55 6, atHeap 30 56 2, atHeap 60 112 6, atHeap 60 115 3,
    1, atHeap 30 58 2, atHeap 60 116 6, atHeap 60 117 2, atHeap 60 114 4,
    atHeap 30 59 3, atHeap 60 118 6])]

theorem twentySevenSeven : Reject 30 27 30 50 true :=
  sound (data := steps8) (by decide +kernel)

private def steps9 : List Step := [
  ([],[
    1, atHeap 120 148 4, atHeap 360 447 7, atHeap 360 438 7, atHeap 360 430 7,
    atHeap 360 427 7, atHeap 360 431 6, atHeap 360 435 3, atHeap 360 439 6, atHeap 360 443 3,
    atHeap 120 149 2, atHeap 360 447 6, atHeap 360 446 4, atHeap 180 217 7, atHeap 180 208 7,
    atHeap 180 205 7, atHeap 180 209 6, atHeap 180 213 3, atHeap 180 217 6, atHeap 180 220 3,
    atHeap 180 221 6, atHeap 180 222 2, atHeap 180 223 6, atHeap 180 219 5, 9,
    atHeap 60 74 6, atHeap 180 216 5, atHeap 60 73 6, atHeap 60 70 2])]

theorem quarter : Reject 120 28 30 37 false :=
  sound (data := steps9) (by decide +kernel)

private def steps10 : List Step := [
  ([1200000150],[
    atHeap 120 150 7, 1, atHeap 120 149 2, atHeap 240 307 7, atHeap 240 288 7,
    atHeap 240 285 7, atHeap 240 289 6, atHeap 240 293 3, atHeap 240 290 2, atHeap 120 148 2,
    atHeap 240 297 7, atHeap 240 296 4, atHeap 240 297 6, atHeap 80 99 2, atHeap 240 294 6,
    atHeap 240 298 3, atHeap 240 295 7, atHeap 240 299 6, atHeap 240 303 3, atHeap 240 307 6,
    atHeap 240 306 4, atHeap 120 151 6, atHeap 120 152 2, atHeap 120 153 6, atHeap 40 51 2,
    atHeap 120 150 6, atHeap 120 146 2, atHeap 120 148 3, atHeap 120 145 6, atHeap 120 141 2,
    atHeap 180 217 7, atHeap 180 208 7, atHeap 180 205 7, atHeap 180 209 6, atHeap 180 213 3,
    atHeap 180 217 6, atHeap 180 216 5, 9, atHeap 120 144 6, atHeap 120 143 3,
    atHeap 360 447 7, atHeap 360 438 7, atHeap 360 430 7, atHeap 360 427 7, atHeap 360 431 6,
    atHeap 360 435 3, atHeap 360 439 6, atHeap 360 443 3, atHeap 360 447 6, atHeap 360 446 4,
    atHeap 180 220 3, atHeap 180 221 6, atHeap 180 222 2, atHeap 180 223 6, atHeap 180 219 5,
    atHeap 60 73 6, atHeap 60 70 2, atHeap 120 140 6, atHeap 120 138 4, atHeap 120 139 6,
    atHeap 120 136 2]),
  ([1200000151],[
    atHeap 360 447 7, atHeap 360 438 7, atHeap 360 430 7, atHeap 360 427 7, atHeap 360 431 6,
    atHeap 360 435 3, atHeap 360 439 6, atHeap 360 443 3, 1, atHeap 120 149 2,
    atHeap 360 447 6, atHeap 360 446 4, atHeap 180 217 7, atHeap 180 208 7, atHeap 180 205 7,
    atHeap 180 209 6, atHeap 180 213 3, atHeap 180 217 6, atHeap 180 220 3, atHeap 180 221 6,
    atHeap 180 222 2, atHeap 120 158 7, atHeap 120 157 7, atHeap 60 79 3, atHeap 120 158 6,
    atHeap 120 154 4, atHeap 60 76 2, atHeap 60 77 6, atHeap 180 219 5, atHeap 180 223 6]),
  ([],[
    8, 0])]

theorem third : Reject 120 28 40 48 false :=
  sound (data := steps10) (by decide +kernel)

private def steps11 : List Step := [
  ([],[
    atHeap 120 158 7, atHeap 120 157 7, atHeap 120 150 7, 1, atHeap 120 149 2,
    9, atHeap 120 146 2, atHeap 240 307 7, atHeap 240 288 7, atHeap 240 285 7,
    atHeap 240 289 6, atHeap 240 293 3, atHeap 240 290 2, atHeap 120 148 2, atHeap 240 297 7,
    atHeap 240 296 4, atHeap 240 297 6, atHeap 80 99 2, atHeap 240 294 6, atHeap 240 298 3,
    atHeap 240 292 7, atHeap 240 292 6, atHeap 240 295 3, atHeap 240 299 6, atHeap 240 303 3,
    atHeap 240 307 6, atHeap 240 306 4, atHeap 120 151 6, atHeap 120 152 2, atHeap 120 153 6,
    atHeap 40 51 2, atHeap 120 150 6, atHeap 60 76 2, atHeap 360 447 7, atHeap 360 438 7,
    atHeap 360 435 5, atHeap 360 439 6, atHeap 360 443 3, atHeap 360 447 6, atHeap 360 446 4,
    atHeap 180 220 7, atHeap 180 217 7, atHeap 180 221 6, atHeap 180 222 2, atHeap 180 223 6,
    atHeap 180 219 5, atHeap 60 77 6, atHeap 120 154 4, atHeap 60 79 3, atHeap 120 158 6])]

theorem evenThree : Reject 120 28 120 145 true :=
  sound (data := steps11) (by decide +kernel)

private def steps12 : List Step := [
  ([],[
    atHeap 120 158 7, atHeap 120 157 7, atHeap 120 150 7, 1, atHeap 120 149 2,
    9, atHeap 120 146 3, atHeap 120 148 2, atHeap 120 143 2, atHeap 120 147 6,
    atHeap 40 50 2, atHeap 120 150 6, atHeap 60 79 3, atHeap 120 158 6, atHeap 120 154 4,
    atHeap 60 76 2, atHeap 360 447 7, atHeap 360 438 7, atHeap 120 148 3, atHeap 120 142 2,
    atHeap 120 145 6, atHeap 360 435 5, atHeap 360 439 6, atHeap 360 443 3, atHeap 360 447 6,
    atHeap 360 446 4, atHeap 180 220 7, atHeap 180 217 7, atHeap 180 221 6, atHeap 180 222 2,
    atHeap 180 223 6, atHeap 180 219 5, atHeap 60 77 6])]

theorem evenSix : Reject 120 28 120 142 true :=
  sound (data := steps12) (by decide +kernel)

private def steps13 : List Step := [
  ([],[
    atHeap 120 158 7, atHeap 120 157 7, atHeap 120 150 7, 1, atHeap 120 149 2,
    9, atHeap 120 144 3, atHeap 120 141 2, atHeap 120 145 6, atHeap 120 146 2,
    atHeap 240 307 7, atHeap 240 288 7, atHeap 240 285 7, atHeap 240 289 6, atHeap 240 293 3,
    atHeap 240 290 2, atHeap 120 148 2, atHeap 240 297 7, atHeap 240 296 4, atHeap 240 297 6,
    atHeap 80 99 2, atHeap 240 294 6, atHeap 240 298 3, atHeap 240 292 7, atHeap 240 292 6,
    atHeap 240 295 3, atHeap 240 299 6, atHeap 240 303 3, atHeap 240 307 6, atHeap 240 306 4,
    atHeap 120 151 6, atHeap 120 152 2, atHeap 120 153 6, atHeap 40 51 2, atHeap 120 150 6,
    atHeap 60 76 2, atHeap 360 447 7, atHeap 360 438 7, atHeap 360 435 5, atHeap 360 439 6,
    atHeap 360 443 3, atHeap 360 447 6, atHeap 360 446 4, atHeap 180 220 7, atHeap 180 217 7,
    atHeap 180 221 6, atHeap 180 222 2, atHeap 180 223 6, atHeap 180 219 5, atHeap 60 77 6,
    atHeap 120 154 4, atHeap 60 79 3, atHeap 120 158 6])]

theorem evenEight : Reject 120 28 120 140 true :=
  sound (data := steps13) (by decide +kernel)

private def steps14 : List Step := [
  ([600000116,600000120,600000126],[
    atHeap 90 187 7, atHeap 90 178 7, atHeap 90 175 7, atHeap 90 179 6, atHeap 90 183 3,
    atHeap 90 187 6, atHeap 90 186 5, 1, atHeap 60 118 4, atHeap 30 59 6,
    atHeap 30 55 2, atHeap 30 56 2, atHeap 30 63 6, atHeap 10 21 2, atHeap 30 60 6,
    atHeap 15 30 2, atHeap 30 58 6, atHeap 30 61 3, atHeap 15 31 2, atHeap 30 62 6]),
  ([600000116,600000120,600000127],[
    atHeap 60 128 7, atHeap 60 127 7, atHeap 30 64 2, atHeap 60 128 6, atHeap 60 126 4,
    atHeap 60 127 6, atHeap 60 124 2]),
  ([600000116,600000120],[
    8, 0]),
  ([600000116,600000121],[
    atHeap 60 167 7, atHeap 60 158 7, atHeap 60 148 7, atHeap 60 145 7, atHeap 60 149 6,
    atHeap 60 150 2, atHeap 60 147 7, atHeap 60 151 6, atHeap 60 155 3, atHeap 90 217 7,
    atHeap 90 208 7, atHeap 90 205 7, atHeap 90 209 6, atHeap 90 213 3, atHeap 90 217 6,
    atHeap 90 216 5, atHeap 30 64 3, atHeap 30 61 2, atHeap 30 65 6, atHeap 30 69 3,
    atHeap 30 73 6, atHeap 60 146 4, atHeap 60 138 7, atHeap 60 130 7, atHeap 60 127 7,
    atHeap 60 131 6, atHeap 60 135 3, atHeap 60 139 6, atHeap 60 143 3, atHeap 60 147 6,
    atHeap 20 53 3, atHeap 60 159 6, atHeap 60 163 3, atHeap 60 167 6, atHeap 90 247 7,
    atHeap 90 238 7, atHeap 90 235 7, atHeap 90 239 6, atHeap 90 243 3, atHeap 90 247 6,
    atHeap 90 246 5, atHeap 30 74 2, atHeap 30 66 2, atHeap 60 128 7, atHeap 60 128 6,
    atHeap 60 124 2, atHeap 60 127 6, atHeap 60 126 4, atHeap 30 67 6, atHeap 30 71 3,
    atHeap 90 187 7, atHeap 90 178 7, atHeap 90 175 7, atHeap 90 179 6, atHeap 90 183 3,
    atHeap 90 187 6, atHeap 90 186 5, 1, atHeap 60 118 4, atHeap 30 63 6,
    atHeap 10 25 3, atHeap 30 75 6, atHeap 30 79 3, atHeap 30 83 6, atHeap 60 166 4]),
  ([600000116],[
    8, 0]),
  ([600000117,600000120],[
    1, atHeap 60 118 2, atHeap 60 116 4, atHeap 60 120 7, atHeap 60 119 2,
    atHeap 60 120 6, atHeap 20 40 2, atHeap 60 117 6, atHeap 60 113 3, atHeap 120 217 7,
    atHeap 120 208 7, atHeap 120 205 7, atHeap 120 209 6, atHeap 120 213 3, atHeap 120 217 6,
    atHeap 120 216 4, atHeap 60 109 6, atHeap 60 105 2, atHeap 30 58 3, atHeap 20 40 3,
    atHeap 60 108 6, atHeap 60 107 3, atHeap 90 157 7, atHeap 90 148 7, atHeap 90 145 7,
    atHeap 90 149 6, atHeap 90 153 3, atHeap 90 157 6, atHeap 90 156 5, atHeap 60 104 6,
    atHeap 120 207 7, atHeap 120 208 6, atHeap 120 204 4, atHeap 60 103 6, atHeap 60 100 2]),
  ([600000117,600000121],[
    atHeap 60 167 7, atHeap 60 158 7, atHeap 60 148 7, atHeap 60 145 7, atHeap 60 149 6,
    atHeap 60 150 2, atHeap 60 147 7, atHeap 60 151 6, atHeap 60 155 3, atHeap 90 217 7,
    atHeap 90 208 7, atHeap 90 205 7, atHeap 90 209 6, atHeap 90 213 3, atHeap 90 217 6,
    atHeap 90 216 5, atHeap 30 64 3, atHeap 30 61 2, atHeap 30 65 6, atHeap 30 69 3,
    atHeap 30 73 6, atHeap 60 146 4, atHeap 60 138 7, atHeap 60 130 7, atHeap 60 127 7,
    atHeap 60 131 6, atHeap 60 135 3, atHeap 60 139 6, atHeap 60 143 3, atHeap 60 147 6,
    atHeap 20 53 3, atHeap 60 159 6, atHeap 60 163 3, atHeap 60 167 6, atHeap 90 247 7,
    atHeap 90 238 7, atHeap 90 235 7, atHeap 90 239 6, atHeap 90 243 3, atHeap 90 247 6,
    atHeap 90 246 5, atHeap 30 74 2, atHeap 30 66 2, atHeap 60 128 7, atHeap 60 128 6,
    atHeap 60 124 2, atHeap 60 127 6, atHeap 60 126 4, atHeap 30 67 6, atHeap 30 71 3,
    atHeap 90 187 7, atHeap 90 178 7, atHeap 90 175 7, atHeap 90 179 6, atHeap 90 183 3,
    atHeap 90 187 6, atHeap 90 186 5, 1, atHeap 60 118 4, atHeap 30 63 6,
    atHeap 10 25 3, atHeap 30 75 6, atHeap 30 79 3, atHeap 30 83 6, atHeap 60 166 4]),
  ([600000117],[
    8, 0]),
  ([],[
    24, 0])]

theorem no58 : Reject 60 58 60 118 true :=
  sound (data := steps14) (by decide +kernel)

private def steps15 : List Step := [
  ([],[
    1, atHeap 120 208 4, atHeap 360 627 7, atHeap 360 618 7, atHeap 360 610 7,
    atHeap 360 607 7, atHeap 360 611 6, atHeap 360 615 3, atHeap 360 619 6, atHeap 360 623 3,
    atHeap 120 209 2, atHeap 360 627 6, atHeap 360 626 4, atHeap 180 307 7, atHeap 180 298 7,
    atHeap 180 295 7, atHeap 180 299 6, atHeap 180 303 3, atHeap 180 307 6, atHeap 180 310 3,
    atHeap 180 311 6, atHeap 180 312 2, atHeap 180 313 6, atHeap 180 309 5, atHeap 360 628 7,
    atHeap 360 624 5, atHeap 360 628 6, atHeap 180 314 4, atHeap 180 306 4, atHeap 90 157 6,
    atHeap 90 156 5, atHeap 60 104 6, atHeap 180 306 5, atHeap 60 103 6, atHeap 60 100 2])]

theorem no88 : Reject 120 88 120 208 true :=
  sound (data := steps15) (by decide +kernel)

private def steps16 : List Step := [
  ([600000086],[
    atHeap 120 197 7, atHeap 180 292 7, atHeap 180 288 7, 1, atHeap 90 147 2,
    atHeap 180 292 6, atHeap 180 291 5, atHeap 90 147 5, atHeap 120 187 7, atHeap 120 178 7,
    atHeap 120 175 7, atHeap 120 179 6, atHeap 120 183 3, atHeap 120 187 6, atHeap 120 186 4,
    atHeap 60 97 6, atHeap 60 96 4, atHeap 30 49 6, atHeap 30 46 2, atHeap 30 47 6,
    atHeap 60 94 4, atHeap 60 98 6, atHeap 120 196 4, atHeap 120 197 6, atHeap 120 193 3,
    atHeap 120 188 7, atHeap 120 180 2, atHeap 120 177 7, atHeap 120 181 6, atHeap 120 185 3,
    atHeap 120 189 6, atHeap 60 96 2, atHeap 60 95 6, atHeap 60 91 3, atHeap 30 45 2,
    atHeap 90 157 7, atHeap 90 155 7, atHeap 90 151 3, atHeap 90 155 6, atHeap 90 154 2,
    atHeap 90 157 6, atHeap 90 156 5, atHeap 30 51 3, atHeap 30 52 6, atHeap 15 26 3,
    atHeap 30 44 6, atHeap 30 40 2, atHeap 30 43 6, atHeap 60 84 4, atHeap 60 88 6,
    atHeap 120 176 4, atHeap 120 168 7, atHeap 120 160 7, atHeap 120 157 7, atHeap 120 161 6,
    atHeap 120 165 3, atHeap 120 169 6, atHeap 120 173 3, atHeap 120 177 6, atHeap 40 63 3]),
  ([600000087,1800000268],[
    atHeap 180 277 7, atHeap 180 268 7, atHeap 180 265 7, atHeap 180 269 6, atHeap 180 273 3,
    atHeap 180 277 6, atHeap 180 276 4, atHeap 180 267 7, atHeap 180 268 6, atHeap 180 264 4,
    atHeap 90 129 5, atHeap 90 133 6, atHeap 90 137 3, 1, atHeap 90 147 2,
    atHeap 90 147 3, atHeap 90 147 5, atHeap 180 292 7, atHeap 180 288 7, atHeap 180 292 6,
    atHeap 180 291 5, atHeap 120 187 7, atHeap 120 178 7, atHeap 120 175 7, atHeap 120 179 6,
    atHeap 120 183 3, atHeap 120 187 6, atHeap 120 186 4, atHeap 60 97 6, atHeap 60 96 4,
    atHeap 30 49 6, atHeap 90 135 5, atHeap 90 139 6, atHeap 90 140 2, atHeap 90 152 7,
    atHeap 90 151 3, atHeap 90 148 2, atHeap 90 152 6, atHeap 45 76 3, atHeap 90 144 6,
    atHeap 90 145 2, atHeap 30 47 3, atHeap 90 141 6, atHeap 90 142 2, atHeap 90 146 6,
    atHeap 45 73 3, atHeap 30 46 2, atHeap 90 138 6]),
  ([600000087,1800000269],[
    atHeap 90 134 2, atHeap 90 129 5, atHeap 90 133 6, atHeap 90 132 2, atHeap 90 134 3,
    atHeap 180 258 7, atHeap 180 257 7, atHeap 60 86 4, atHeap 180 258 6, atHeap 180 254 4,
    atHeap 90 131 6]),
  ([600000087],[
    8, 0]),
  ([],[
    24, 0])]

theorem no57 : Reject 90 57 90 147 true :=
  sound (data := steps16) (by decide +kernel)

end IMark.Long.Rank.Phase14.Exit.Gate
