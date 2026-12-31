import IMark.Research.PhaseDensity

/-!
# Single-step transport for extra zeros in either starred row

The score keeps the accumulated exponent of two in the eight states
0 through 7. A net exponent j of three is encoded by w = j+3.
-/

namespace IMark.Long.Front

structure Config where
  u : Nat
  v : Nat
  score : Nat → Nat → Nat

namespace Config

variable (g : Config)

def Extra (x : Nat) : Prop := ¬ Matching.Ideal g.u g.v x ∧ value g.u g.v x = 0

def Valid (x i : Nat) : Prop :=
  g.Extra x ∧ i ≤ 7 ∧ g.score i (x%30) ≤ 72

def Next (x i C : Nat) : Prop :=
  ∃ y v w, g.Valid y v ∧ w ≤ 6 ∧
    g.score v (y%30)+25 ≤ g.score i (x%30)+8*w ∧
    27*(2^v*y) ≤ 3^w*(2^i*x)+C ∧ 3^w*(2^i*x) ≤ 27*(2^v*y)+C

def Jump : Prop :=
  ∀ x i, 54000 ≤ x → g.Valid x i → g.Extra (x+30) ∨ g.Next x i 2000000

def Steps (B C : Nat) : Prop :=
  ∀ x i, B ≤ x → g.Valid x i → g.Next x i C

end Config
end IMark.Long.Front
