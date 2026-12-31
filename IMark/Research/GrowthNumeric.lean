import IMark.Research.GrowthSamples
import IMark.Research.GrowthParity

/-!
# Exact numerical traces in a square of ordinary outcomes

Read an ordinary array sufficiently far inside both exponent axes.
At offset 5t the true value is 1 or 2 according to the parity of the
total number of factors 2 and 3 in t. This formula depends on the
relative offset alone. At all other interior offsets the value is at
most two, since there is a losing subtraction option and all exact
division options are losing whenever the position is not itself losing.
-/

namespace IMark.Long.GrowthNumeric

open GrowthSquare GrowthBits
open Rank (Star)

variable {u v B N i j n t L : Nat}

/-- At sufficiently deep vertices the digit depends only on t.
The depth requirement t ≤ i,j is convenient, not optimal. -/
theorem center (g : Star u v) (sq : Everywhere (Ordinary u v L) B N)
    (hi : i < N) (hj : j < N) (ht : 0 < t) (hL : 5*t ≤ L)
    (hi' : t ≤ i) (hj' : t ≤ j) :
    value u v (place B i j + 5*t) = symbol (GrowthParity.odd t) := by
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    cases i with
    | zero => omega
    | succ i =>
    cases j with
    | zero => omega
    | succ j =>
    let a := place B (i+1) (j+1)
    have h₂ : a = 2*place B i (j+1) := up_two _ _ _
    have h₃ : a = 3*place B (i+1) j := up_three _ _ _
    have hs : u ≤ 2 ∧ v ≤ 4 := by unfold Star at g; omega
    have left : value u v (a+5*t-v) = 0 := by
      rw [Nat.add_sub_assoc (show v ≤ 5*t by omega)]
      exact (sq _ _ hi hj _ (by omega)).mpr (by unfold Star at g; omega)
    have right : value u v (a+5*t-u) = 0 := by
      rw [Nat.add_sub_assoc (show u ≤ 5*t by omega)]
      exact (sq _ _ hi hj _ (by omega)).mpr (by unfold Star at g; omega)
    apply GrowthWeight.local_rule g (by omega) left right
    · intro h k
      exact GrowthParity.core ht (by omega) (by omega)
    · intro d
      have eq := ih (t/2) (by omega) (i := i) (j := j+1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      rw [GrowthParity.flip (d := 2) (.inl rfl) ht (by omega),Bool.not_not,
        show (a+5*t)/2 = place B i (j+1)+5*(t/2) by omega]
      exact eq
    · intro d
      have eq := ih (t/3) (by omega) (i := i+1) (j := j) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      rw [GrowthParity.flip (d := 3) (.inr rfl) ht (by omega),Bool.not_not,
        show (a+5*t)/3 = place B (i+1) j+5*(t/3) by omega]
      exact eq

private theorem limited {a b : Nat} (hs : a = 0 ∨ b = 0) {l : List Nat}
    (hl : ∀ z ∈ l, z = 0) : mex (a::b::l) ≤ 2 := by
  apply Nat.le_of_not_gt
  intro h
  have one := mem_of_lt_mex (show 1 < mex (a::b::l) by omega)
  have two := mem_of_lt_mex h
  simp only [List.mem_cons] at one two
  grind

private theorem child {d : Nat} (g : Star u v) (hd : d = 2 ∨ d = 3)
    (ht : d ∣ t) (hne : t%5 ≠ 0) (off : ¬ (t%5 = u ∨ t%5 = v)) :
    t/d%5 = u ∨ t/d%5 = v := by
  have eq : (d%5*(t/d%5))%5 = t%5 := by rw [← Nat.mul_mod,Nat.mul_div_cancel' ht]
  have cases : t/d%5 = 0 ∨ t/d%5 = 1 ∨ t/d%5 = 2 ∨ t/d%5 = 3 ∨ t/d%5 = 4 := by omega
  rcases hd with rfl|rfl <;> rcases cases with e|e|e|e|e <;> rw [e] at eq ⊢ <;>
    unfold Star at g <;> omega

theorem side (g : Star u v) (sq : Everywhere (Ordinary u v L) B N)
    (hi : i+1 < N) (hj : j+1 < N) (ht : 5 ≤ t) (hL : t ≤ L)
    (noncentral : t%5 ≠ 0) : value u v (place B (i+1) (j+1) + t) ≤ 2 := by
  by_cases ideal : t%5 = u ∨ t%5 = v
  · rw [(sq _ _ hi hj _ hL).mpr ideal]
    omega
  let a := place B (i+1) (j+1)
  have hs : u ≤ 2 ∧ v ≤ 4 := by unfold Star at g; omega
  change value u v (a+t) ≤ 2
  rw [real_follows g.pos.1 g.pos.2 0 _ (by omega)]
  apply limited
  · rw [Nat.add_sub_assoc (show v ≤ t by omega),Nat.add_sub_assoc (show u ≤ t by omega)]
    rw [sq _ _ hi hj (t-v) (by omega),sq _ _ hi hj (t-u) (by omega)]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  intro z hit
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hit
  obtain ⟨d,hd,_,_,div,rfl⟩ := mem_divisions.mp hm
  simp at hd
  rcases hd with rfl|rfl
  · have h₂ : a = 2*place B i (j+1) := up_two _ _ _
    rw [show (a+t)/2 = place B i (j+1)+t/2 by omega]
    apply (sq i (j+1) (by omega) hj (t/2) (by omega)).mpr
    exact child g (.inl rfl) (by omega) noncentral ideal
  · have h₃ : a = 3*place B (i+1) j := up_three _ _ _
    rw [show (a+t)/3 = place B (i+1) j+t/3 by omega]
    apply (sq (i+1) j hi (by omega) (t/3) (by omega)).mpr
    exact child g (.inr rfl) (by omega) noncentral ideal

theorem low (g : Star u v) (sq : Everywhere (Ordinary u v L) B N)
    (hi : i < N) (hj : j < N) (ht : 5 ≤ t) (hL : t ≤ L)
    (hi' : t ≤ i) (hj' : t ≤ j) : value u v (place B i j + t) ≤ 2 := by
  by_cases d : t%5 = 0
  · have e := center g sq hi hj (t := t/5) (by omega) (by omega) (by omega) (by omega)
    rw [show 5*(t/5) = t by omega] at e
    rw [e]
    unfold symbol
    split <;> decide
  cases i with
  | zero => omega
  | succ i =>
  cases j with
  | zero => omega
  | succ j => exact side g sq hi hj ht hL d

end IMark.Long.GrowthNumeric
