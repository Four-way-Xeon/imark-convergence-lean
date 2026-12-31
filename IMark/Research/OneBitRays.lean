import IMark.Research.OneBitIntervals
import IMark.Research.SparseRay14Results
import IMark.Research.SparseRayResults

/-!
# Sixty fixed starts refute millions of common delays

Each of three known late disagreements excludes every delay in an
explicit interval, for every one-bit test. The witnessing start in
the set of sixty is allowed to depend on the delay and on the test.
-/

namespace IMark.Long.OneBit

open Rank Sparse

variable {u v a b m d : Nat}

/-- One fixed block of starts certifies failure at every proposed
single-heap delay below the displayed cap. -/
def Refutes (u v b cap : Nat) :=
  ∀ d, 36 ≤ d → d ≤ cap → ∀ z, Miss u v b d z

theorem Refutes.lower {cap : Nat} {z : Kind} (h : Refutes u v b cap) (hb : v ≤ b)
    (hd : 36 ≤ d) (test : All z u v d) : cap < d := by
  apply Nat.lt_of_not_ge
  intro bound
  obtain ⟨j,_,bad⟩ := h d hd bound z
  exact bad (test _ (by omega))

/-- A uniform lower bound on the number of distinct failing starts
for each delay up to one million. -/
def Million (u v b n : Nat) :=
  ∀ d, 36 ≤ d → d ≤ 1000000 → ∀ z, n ≤ failures u v b (72*n) d z

private theorem inverse_split (g : Star u v) (hz : value u v m = 0)
    (flip : ∀ f, Follows u v a f → (f m = 0 ↔ f (a+(v-1)) ≠ 0)) : Split u v a m := by
  have hf := (guess_zero_legal g a).1
  have pos := g.pos
  refine ⟨_,hf,?_⟩
  intro eq
  have ne := (flip _ hf).mp (eq.mpr hz)
  apply ne
  rw [guess,ite_eq_right (by omega)]

theorem split14 : Split 1 4 rayStart14 (rayStart14+3694345) :=
  inverse_split (.inl ⟨rfl,rfl⟩) ray14.truth ray14.inverse

theorem split23 : Split 2 3 rayStart (rayStart+3149505) :=
  inverse_split (.inr ⟨rfl,rfl⟩) ray23.truth ray23.inverse

theorem triple_split23 : Split 2 3 tripleStart (tripleStart+3926100) :=
  inverse_split (.inr ⟨rfl,rfl⟩) triple23.truth triple23.inverse

theorem refutes14 : Refutes 1 4 (rayStart14+12) 3694247 := by
  intro d hd cap z
  exact split14.miss (.inl ⟨rfl,rfl⟩) (by decide +kernel) (by decide +kernel)
    (by omega) hd (by omega) z

theorem refutes23 : Refutes 2 3 (rayStart+14) 3149423 := by
  intro d hd cap z
  exact split23.miss (.inr ⟨rfl,rfl⟩) (by decide +kernel) (by decide +kernel)
    (by omega) hd (by omega) z

theorem triple_refutes23 : Refutes 2 3 (tripleStart+5) 3926015 := by
  intro d hd cap z
  exact triple_split23.miss (.inr ⟨rfl,rfl⟩) (by decide +kernel) (by decide +kernel)
    (by omega) hd (by omega) z

theorem million14 : Million 1 4 (rayStart14+12) 37421 := by
  intro d hd cap z
  exact split14.count (.inl ⟨rfl,rfl⟩) (by decide +kernel) (by decide +kernel)
    (by omega) hd (by omega) z

theorem million23 : Million 2 3 (rayStart+14) 29854 := by
  intro d hd cap z
  exact split23.count (.inr ⟨rfl,rfl⟩) (by decide +kernel) (by decide +kernel)
    (by omega) hd (by omega) z

theorem triple_million23 : Million 2 3 (tripleStart+5) 40640 := by
  intro d hd cap z
  exact triple_split23.count (.inr ⟨rfl,rfl⟩) (by decide +kernel) (by decide +kernel)
    (by omega) hd (by omega) z

end IMark.Long.OneBit
