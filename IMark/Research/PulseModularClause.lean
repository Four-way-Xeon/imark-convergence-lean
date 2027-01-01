import IMark.Research.AffineSampleClause

/-!
# A modular obstruction to copies of the opening

Row 10*i+j has coefficient 5*2^i*3^j. Column t denotes the
heap a*(k+10) + floor(a*δ/7776) + t - 48. The k in this
formula is arbitrary. On rows whose coefficient a is divisible
by 30*7776, the positive sampled offsets are exactly the opening
tests at multiples of n = 7776*(k+10)+δ.

The first 208 slots of every row are available. The 25 largest
rows also have room for longer offsets. All accesses including
those to parents are checked prior to use.
-/

namespace IMark.Long.Pulse.Modular

open Rank.Transfer.Check
open AffineSample.Scheme (play)

def initial (u : Nat) :=
  if u = 1 then 0x290a4a14294a142828285294a4a5292850a4290a5294a5294a5294a5294a5294a528524a509294a4a5094292942850a42529290a5284a4294a1429094a5294250a4a149429285290a490a5294a4a10a5
  else 0x8622318c318c6230c6318621886318c6318c6230c6188c6318c62188c6230c631862188631886318c6218862188c62318863118620c61886231886230c631862308c6118c31886230c606318c6230863

def origin (δ k : Nat) := 7776*(k+10)+δ
def coeff (r : Nat) := 5*2^(r/10)*3^(r%10)
def base (δ r : Nat) := 10*coeff r + coeff r*δ/7776 - 48
def scale (r : Nat) := coeff r / 233280
def sample (u t : Nat) := (t+(19-6*u)-48)/30
def opening (u t : Nat) := 30*sample u t-(19-6*u)

def large (r : Nat) := 5 ≤ r/10 ∧ 5 ≤ r%10
def valid (r t : Nat) := r < 100 ∧ (208 ≤ t → large r ∧ t < 672)
def p (r t : Nat) :=
  1 + if t < 208 then 208*r+t else 20800+464*(5*(r/10-5)+(r%10-5))+(t-208)

def index (x : Nat) :=
  if x-1 < 20800 then (x-1)/208 else
    let a := (x-1-20800)/464
    10*(5+a/5)+(5+a%5)

def slot (x : Nat) :=
  if x-1 < 20800 then (x-1)%208 else 208+(x-1-20800)%464

def parent (r d : Nat) := if d = 2 then r-10 else r-1
def column (δ r t d : Nat) := (base δ r+t)/d - base δ (parent r d)

def gate (δ r t d : Nat) : Prop :=
  coeff r = d*coeff (parent r d) ∧ d ∣ base δ r+t ∧
    base δ (parent r d) ≤ (base δ r+t)/d ∧ valid (parent r d) (column δ r t d)

def marked (u δ r t : Nat) : Prop :=
  1 ≤ sample u t ∧ sample u t ≤ 21 ∧ 6 ≤ r/10 ∧ 6 ≤ r%10 ∧
    coeff r = 233280*scale r ∧ scale r = 2^(r/10-6)*3^(r%10-6) ∧
    base δ r+t = 30*scale r*origin δ 0 + opening u t

instance (r : Nat) : Decidable (large r) := by unfold large; infer_instance
instance (r t : Nat) : Decidable (valid r t) := by unfold valid; infer_instance
instance (δ r t d : Nat) : Decidable (gate δ r t d) := by unfold gate; infer_instance
instance (u δ r t : Nat) : Decidable (marked u δ r t) := by unfold marked; infer_instance

def row (u δ r t j : Nat) : Clause :=
  if valid r t ∧ 5 ≤ base δ r+t then
    let x := p (parent r 2) (column δ r t 2)
    let y := p (parent r 3) (column δ r t 3)
    let v := 5-u
    if j = 0 ∧ v ≤ t ∧ 6 ∣ coeff r ∧
        (2 ∣ base δ r+t → gate δ r t 2) ∧ (3 ∣ base δ r+t → gate δ r t 3) then
      play (p r t) (p r (t-u)) (p r (t-v)) x y (base δ r+t)
    else if j = 1 ∧ u ≤ t then neg (p r t) ||| neg (p r (t-u))
    else if j = 2 ∧ v ≤ t then neg (p r t) ||| neg (p r (t-v))
    else if j = 3 ∧ gate δ r t 2 then neg (p r t) ||| neg x
    else if j = 4 ∧ gate δ r t 3 then neg (p r t) ||| neg y
    else if j = 5 ∧ marked u δ r t then
      if (initial u).testBit (opening u t) then pos (p r t) else neg (p r t)
    else top
  else top

def inputs (u δ z : Nat) : Clause :=
  row u δ ((z-1)/8192) ((z-1)/8%1024) ((z-1)%8)

end IMark.Long.Pulse.Modular
