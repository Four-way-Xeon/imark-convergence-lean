import IMark.Research.Transfer14Check

/-!
# Two forbidden return positions of the step-twenty opening

Rows have coordinates (a,b), encoded as 7a+b. The heap at column t
is floor(X/(2^a*3^b))+t-30. The origin X has one of the two specified
residues modulo 2^8*3^6. All rows containing game clauses have row
coefficient divisible by six. The last row and last column of the
exponent rectangle supply free boundary data.
-/

namespace IMark.Long.PeriodClock

open Rank.Transfer.Check

def modulus := 186624
def residue (m : Nat) := if m = 0 then 93312 else 124416
def factor (r : Nat) := 2^(r/7)*3^(r%7)
def coeff (r : Nat) := 2^(8-r/7)*3^(6-r%7)
def phase (m r : Nat) := residue m / factor r
def span (r : Nat) := 4600 / factor r + 60

def offset : Nat → Nat
  | 0 => 1
  | 1 => 4661
  | 2 => 6254
  | 3 => 6825
  | 4 => 7055
  | 5 => 7171
  | 6 => 7249
  | 7 => 7315
  | 8 => 9675
  | 9 => 10501
  | 10 => 10816
  | 11 => 10961
  | 12 => 11049
  | 13 => 11118
  | 14 => 11181
  | 15 => 12391
  | 16 => 12834
  | 17 => 13021
  | 18 => 13123
  | 19 => 13197
  | 20 => 13261
  | 21 => 13322
  | 22 => 13957
  | 23 => 14208
  | 24 => 14331
  | 25 => 14412
  | 26 => 14479
  | 27 => 14541
  | 28 => 14601
  | 29 => 14948
  | 30 => 15103
  | 31 => 15194
  | 32 => 15264
  | 33 => 15327
  | 34 => 15388
  | 35 => 15448
  | 36 => 15651
  | 37 => 15758
  | 38 => 15833
  | 39 => 15898
  | 40 => 15959
  | 41 => 16019
  | 42 => 16079
  | 43 => 16210
  | 44 => 16293
  | 45 => 16360
  | 46 => 16422
  | 47 => 16482
  | 48 => 16542
  | 49 => 16602
  | 50 => 16697
  | 51 => 16768
  | 52 => 16831
  | 53 => 16892
  | 54 => 16952
  | 55 => 17012
  | 56 => 17072
  | 57 => 17149
  | 58 => 17214
  | 59 => 17275
  | 60 => 17335
  | 61 => 17395
  | 62 => 17455
  | _ => 17515

def opening : Nat := 0x3188c18c23186230c606318c6230c6218c6188c6230c60c62318863118c218c4618863118620c623188c6230c63188c31886318623188c3186311862318c6188c6230863188c21886318623188c31886231886218862188c318c63188631886318c6230862188c31886230862188c318862308621886318c6230862188c21886218862188631886318c231862318c6318c218862308c6118c231862318c6318c21886230862188c631862308c6118c21886230c62188c31886230862188c318c6230862188c31886230c60631831886230c62188c31886230862188c31886230c62188c31886230862188c3188623086218c6318c63188631886318c6318c6318c6318c6230c631886318c6318c63188c318862308c61186218862308c6118c231862308c6118c231862308c61186231862308c6118c218863188c61186206318c6230862188c318c62188621886318c623086318c6318c62188c6230c62318c318c6230c62318863186230c623188c61186218c4630863118623188c318c61186218c46188c61186218c4618c23118c218862318c6318c231862308c6118620c62318c318c6230c62188c318c6230c62318831886230863188c318c6230c62318c318621886318c6230862188c631846308c6318c631846318c6118622318c318c6230c6318621886318c6318c6230c6188c6318c62188c6230c631862188631886318c6218862188c62318863118620c61886231886230c631862308c6118c31886230c606318c6230863

def atom (r t : Nat) := offset r+t

def active (r : Nat) : Prop := r < 56 ∧ r%7 < 6

instance (r : Nat) : Decidable (active r) := by unfold active; infer_instance

def halfCol (m r t : Nat) := (t+phase m r%2)/2+15
def thirdCol (m r t : Nat) := (t+phase m r%3)/3+20

def rule (m r t k : Nat) : Clause :=
  if active r ∧ 3 ≤ t ∧ t < span r then
    let a := atom r t
    let b := atom r (t-2)
    let c := atom r (t-3)
    let h := atom (r+7) (halfCol m r t)
    let q := atom (r+1) (thirdCol m r t)
    if k = 0 then
      pos a ||| pos b ||| pos c |||
      (if 2 ∣ phase m r+t then pos h else 0) ||| (if 3 ∣ phase m r+t then pos q else 0)
    else if k = 1 then neg a ||| neg b
    else if k = 2 then neg a ||| neg c
    else if k = 3 ∧ 2 ∣ phase m r+t then neg a ||| neg h
    else if k = 4 ∧ 3 ∣ phase m r+t then neg a ||| neg q
    else top
  else top

def sample (t : Nat) : Clause :=
  if 1221 ≤ t ∧ t ≤ 4441 ∧ t%20 = 1 then
    if opening.testBit t then pos (atom 0 (t+30)) else neg (atom 0 (t+30))
  else top

def input (m n : Nat) : Clause :=
  let r := (n-1)/65536
  let i := ((n-1)/8)%8192
  if r = 63 then sample i else rule m r i ((n-1)%8)

end IMark.Long.PeriodClock
