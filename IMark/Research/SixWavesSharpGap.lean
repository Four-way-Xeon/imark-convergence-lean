import IMark.Research.SixWavesSharpEight
import IMark.Research.SparseRange

/-!
# The long interval without a reset

Set the initial values to zero and leave cell 8z-44 as the last
initial multiple of three. This prevents the last potential jump
at cell 8z-39. Every later jump up to cell 12z-15 is impossible,
because one half is odd or its own half is a true zero.
-/

namespace IMark.Long.SixWaves.Sharp
open Tracks
local notation "G" => value 3 15
variable {a z n : Nat} {f : Nat → Nat}

/-- First integer restart for which cell 8z-44 need not be updated. -/
def start (z : Nat) := 24*z-146

def trial (z : Nat) := guess 3 15 (start z) 0

theorem legal (h : Band z) (later : start z ≤ a) : Legal 3 15 a (trial z) := by
  have := h.large
  have l : Legal 3 15 (start z) (trial z) :=
    guess_legal (by decide) (by decide) (by unfold start; omega) (by decide)
  have r := Sparse.legal_later (by decide) (by decide) l (a-start z)
  rwa [Nat.add_sub_of_le later] at r

theorem no_jump (h : Band z) (lo : 8*z ≤ n+33) (hi : n+15 ≤ 12*z)
    (row : n%6 = 3) : ¬ Jump n := by
  have := h.large
  have := h.mult
  rintro ⟨l,r⟩
  by_cases e : 2 ∣ (n-1)/2
  · by_cases d : 4 ∣ (n-1)/2
    · exact no_double (by omega) e
        (h.middle (by omega) (by omega) (by omega) (by omega)) l
    exact no_double (by omega) (by omega)
      (h.middle (by omega) (by omega) (by omega) (by omega)) r
  exact no_odd e (by omega) l

private theorem move (hf : Follows 3 15 a f) (late : a+45 ≤ 3*n)
    (row : n%6 = 3) (b : ¬Jump n) (old : f (3*(n-6)) ≠ 0) : f (3*n) ≠ 0 := by
  intro hit
  obtain ⟨l,r,_⟩ := (scaled_update hf (by omega)).mp hit
  apply b
  constructor
  · apply Classical.byContradiction
    intro clear
    exact l (zero hf (by omega) (by rwa [show n-1-5=n-6 by omega])
      (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
      (unit_even (by omega) (by omega)) clear)
  apply Classical.byContradiction
  intro clear
  exact r (zero hf (by omega)
    (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
    (by rwa [show n-5-1=n-6 by omega]) (unit_even (by omega) (by omega)) clear)

/-- Every odd row in the gap retains the complement of the last seed bit.
No bound on the numerical values of that seed is required. -/
theorem inverse (h : Band z) (hf : Follows 3 15 (start z) f)
    (lo : 8*z ≤ n+39) (hi : n+15 ≤ 12*z) (row : n%6 = 3) :
    f (3*n) = 0 ↔ f (start z+14) ≠ 0 := by
  have := h.large
  have := h.mult
  have eq : start z+146=24*z := by unfold start; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have free := ((real.1 n (by omega)).mp (h.rise (by omega) hi row)).2.2.1
    by_cases first : n+39 = 8*z
    · have l : f (3*(n-1)) ≠ 0 := fun hit =>
        ((scaled_update hf (by omega)).mp hit).2.2.2 (by omega) (final_jump h first).1
      rw [scaled_update hf (by omega),show 3*(n-5)=start z+14 by omega]
      exact ⟨fun p => p.2.1,fun p => ⟨l,p,free,fun d => by omega⟩⟩
    refine Iff.trans ?_ (ih (n-6) (by omega) (by omega) (by omega) (by omega))
    refine ⟨?_,carry hf (by omega) (by omega) free⟩
    intro hit
    exact Classical.byContradiction fun old =>
      move hf (by omega) row (no_jump h (by omega) hi row) old hit

theorem errors (h : Band z) (lo : 8*z ≤ n+39) (hi : n+15 ≤ 12*z)
    (row : n%6 = 3) : G (3*n) = 0 ∧ trial z (3*n) ≠ 0 := by
  have := h.large
  refine ⟨h.rise (by omega) hi row,?_⟩
  intro hit
  apply (inverse h (legal h (Nat.le_refl _)).1 lo hi row).mp hit
  unfold trial
  rw [guess,ite_eq_right (by omega)]

/-- One step before the common tail, the original seed bit is read back. -/
theorem echo (h : Band z) (hf : Follows 3 15 (start z) f) :
    f (36*z-30) = 0 ↔ f (start z+14) = 0 := by
  have := h.large
  have := h.mult
  have eq : start z+146=24*z := by unfold start; omega
  have inv := inverse (n := 12*z-10-5) h hf (by omega) (by omega) (by omega)
  rw [show 36*z-30=3*(12*z-10) by omega]
  constructor
  · intro hit
    exact Classical.byContradiction fun no =>
      ((scaled_update hf (by omega)).mp hit).2.1 (inv.mpr no)
  intro hit
  exact zero hf (by omega) (fun z => inv.mp z hit)
    (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
    (unit_even (by omega) (by omega)) (no_odd (by omega) (by omega))

/-- The disagreement is still visible at this last even cell.
The trial has a zero there and true play has a nonzero. -/
theorem last (h : Band z) :
    trial z (36*z-30) = 0 ∧ G (36*z-30) ≠ 0 := by
  have := h.large
  have := h.mult
  have hf := (legal h (Nat.le_refl _)).1
  have eq : start z+146=24*z := by unfold start; omega
  obtain ⟨yes,no⟩ := errors (n := 12*z-10-5) h (by omega) (by omega) (by omega)
  rw [show 36*z-30=3*(12*z-10) by omega]
  exact ⟨zero hf (by omega) no
    (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
    (unit_even (by omega) (by omega)) (no_odd (by omega) (by omega)),
    fun hit => ((real.1 _ (by omega)).mp hit).2.1 yes⟩

end IMark.Long.SixWaves.Sharp
