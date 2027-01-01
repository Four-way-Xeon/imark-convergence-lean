import IMark.Research.InverseGrid
import IMark.Research.TransferReverse

/-!
# Uniform resetting on a negative-offset array

On the reversed axis the word for the c updates ending at offset t
is read from t+c-1 down to t. It must recover the same v-bit window
from arbitrary input. Matching the two parent rows through R offsets
therefore forces the child through 2(R+1)-c offsets. In particular
all positive offsets of a resetting grid are fixed by its first
c-1 positive offsets, even among competitors with no reset hypothesis.
-/

namespace IMark.Long.Inverse

open Rank

variable {u v c n q K s t R : Nat} {i j : Int} {X Y : Plane}
  {H p : Nat → Bool} {Q : Nat → Prop}

def On (u v : Nat) (H p : Nat → Bool) (s c : Nat) :=
  ∀ t, s ≤ t → t < s+c → Rule u v H p t

def Resets (u v c : Nat) (H : Nat → Bool) :=
  ∀ s p q, On u v H p s c → On u v H q s c →
    ∀ r, r < v → p (s+r) = q (s+r)

def Resolves (u v c : Nat) (X : Plane) :=
  ∀ i j, Resets u v c (gate X i j)

private def finish (u v N : Nat) (B a : Nat → Bool) (m : Nat) : Bool :=
  if 0 < u ∧ u < v ∧ N < m then
    !(B m || finish u v N B a (m-u) || finish u v N B a (m-v))
  else a m
termination_by m
decreasing_by all_goals omega

private theorem reverse_trace {x : Nat} {B : Nat → Bool} (g : Star u v)
    (size : s+c+v ≤ x) (input : ∀ t, s ≤ t → t < s+c → B (x-t) = H t)
    (a : On u v H p s c) :
    Rank.Tracks u v (x+1-(s+c+v)) B (finish u v (x-s) B (fun m => p (x-m))) := by
  intro m le
  have := g.pos
  by_cases tail : x-s < m
  · rw [finish,ite_eq_left ⟨g.pos.1,g.pos.2,tail⟩]
  rw [finish,ite_eq_right (by omega),finish,ite_eq_right (by omega),
    finish,ite_eq_right (by omega)]
  have gateAt := input (x-m) (by omega) (by omega)
  rw [show x-(x-m) = m by omega] at gateAt
  rw [gateAt,show x-(m-u) = x-m+u by omega,show x-(m-v) = x-m+v by omega]
  exact a (x-m) (by omega) (by omega)

private theorem reverse_window {x : Nat} {B : Nat → Bool} (g : Star u v)
    (sync : Sync u v c B) (size : s+c+v ≤ x)
    (input : ∀ t, s ≤ t → t < s+c → B (x-t) = H t)
    {r : Nat → Bool} (a : On u v H p s c) (b : On u v H r s c) :
    ∀ k, k < v → p (s+k) = r (s+k) := by
  intro k hk
  have eq := sync _ _ _ (reverse_trace g size input a) (reverse_trace g size input b)
    (x-(s+k)) (by omega)
  rw [finish,ite_eq_right (by omega),finish,ite_eq_right (by omega),
    show x-(x-(s+k)) = s+k by omega] at eq
  exact eq

/-- A bound from the game passes to all exponent rows at once, with
the same numerical bound, including the word ending at the centre. -/
theorem Limit.resolves (a : Limit u v Q X) (g : Star u v) (bound : PaperBound u v c) :
    Resolves u v c X := by
  intro i j s p r hp hr
  let K := i.natAbs+j.natAbs+s+c+v+1
  have hi : i.natAbs < K := by unfold K;omega
  have hj : j.natAbs < K := by unfold K;omega
  obtain ⟨n,q,hn,hq,_,f⟩ := a K
  have large := center_size (j := j) hn hq (Nat.le_of_lt hi)
  apply reverse_window (x := center n q i j) g (zero_of_bound g bound) _ _ hp hr
  · unfold K at large
    omega
  intro t _ ht
  exact f.input hn hq hi hj (by unfold K;omega)

/-- A local equality result requiring agreement only of the division
inputs in the window. -/
theorem Resolves.local_eq (reset : Resolves u v c X) (g : Star u v)
    (a : Law u v X) (b : Law u v Y)
    (same : ∀ z, t ≤ z → z < t+c → gate X i j z = gate Y i j z) :
    X i j t = Y i j t := by
  apply reset i j t _ _ (fun z _ _ => a i j z) _ 0 (by have := g.pos;omega)
  intro z lo hi
  unfold Rule
  rw [same z lo hi]
  exact b i j z

/-- A finite prefix inflates under the passage from both parents
to their common child. Offset zero is deliberately left out. -/
theorem Resolves.inflate (reset : Resolves u v c X) (g : Star u v)
    (a : Law u v X) (b : Law u v Y)
    (left : ∀ z, 0 < z → z ≤ R → X (i-1) j z = Y (i-1) j z)
    (down : ∀ z, 0 < z → z ≤ R → X i (j-1) z = Y i (j-1) z)
    (pos : 0 < t) (room : t+c ≤ 2*(R+1)) : X i j t = Y i j t := by
  apply reset.local_eq g a b
  intro z lo hi
  unfold gate
  congr 1
  · by_cases h : 2 ∣ z
    · rw [left _ (by omega) (by omega)]
    simp [h]
  by_cases h : 3 ∣ z
  · rw [down _ (by omega) (by omega)]
  simp [h]

theorem Resolves.unique (reset : Resolves u v c X) (g : Star u v)
    (a : Law u v X) (b : Law u v Y)
    (small : ∀ i j t, 0 < t → t < c → X i j t = Y i j t) :
    ∀ i j t, 0 < t → X i j t = Y i j t := by
  intro i j t pos
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases early : t < c
    · exact small i j t pos early
    exact reset.inflate (R := t-1) g a b
      (fun z hz le => ih z (by omega) _ _ hz)
      (fun z hz le => ih z (by omega) _ _ hz) pos (by omega)

end IMark.Long.Inverse
