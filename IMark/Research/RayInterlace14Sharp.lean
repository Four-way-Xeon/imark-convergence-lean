import IMark.Research.RayInterlace14Match
import IMark.Research.SparseGenerate

/-!
# Two pairs forced to use the same centre

The bound of two is sharp for the six candidates of `Matches`. This
does not rule out a different injection using other candidate sets.
-/

namespace IMark.Long.FirstEvent14.Interlace

open Drift (Z)

private def rows : List Sparse.Line :=
  (sparse% 1 4 from 687240 length 300 seeds 0,0).1

private theorem known (j : Nat) : Sparse.Known 1 4 (Sparse.get rows j) :=
  Sparse.checked_sound (ls := rows) (by decide) (by decide) (by decide +kernel) j

private theorem read_iff (j x : Nat) (b : Bool)
    (test : let w := Sparse.get rows j
      w.start ≤ x ∧ x-w.start < w.size ∧ w.bits.testBit (x-w.start) = b) :
    Z x ↔ b := by
  obtain ⟨l,u,t⟩ := test
  have e := known j _ u
  rw [Nat.add_sub_cancel' l,t] at e
  exact e.symm

private theorem off (j x : Nat)
    (test : let w := Sparse.get rows j
      w.start ≤ x ∧ x-w.start < w.size ∧ w.bits.testBit (x-w.start) = false) :
    ¬ Z x := fun h => Bool.false_ne_true ((read_iff j x false test).mp h)

/-- Both sources have a partner and their only possible six-candidate
match is 57280. -/
theorem sharp :
    Pair 6363 ∧ Pair 19093 ∧
    (∀ c, Matches 6363 c ↔ c=57280) ∧ (∀ c, Matches 19093 c ↔ c=57280) := by
  have x : Pair 6363 := ⟨⟨by decide,
    (read_iff 7 6363 true (by decide +kernel)).mpr rfl⟩,
    (read_iff 7 12723 true (by decide +kernel)).mpr rfl⟩
  have a := off 7 9545 (by decide +kernel)
  have b := off 7 19090 (by decide +kernel)
  have c := off 7 38190 (by decide +kernel)
  have d := off 7 28640 (by decide +kernel)
  have e := off 3 114570 (by decide +kernel)
  have f := off 4 85925 (by decide +kernel)
  have g := off 2 171850 (by decide +kernel)
  have h := off 0 343710 (by decide +kernel)
  have t := (read_iff 6 57280 true (by decide +kernel)).mpr rfl
  refine ⟨x,(advance x ⟨a,b⟩).1,?_,?_⟩
  · intro k
    constructor
    · intro q
      have o := q.options
      have u := q.2.1
      have : k=9545 ∨ k=19090 ∨ k=38190 ∨ k=28640 ∨ k=57280 ∨ k=114570 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (a u)
      · exact False.elim (b u)
      · exact False.elim (c u)
      · exact False.elim (d u)
      · rfl
      · exact False.elim (e u)
    · rintro rfl
      exact ⟨by decide,t,by decide⟩
  · intro k
    constructor
    · intro q
      have o := q.options
      have u := q.2.1
      have : k=28640 ∨ k=57280 ∨ k=114570 ∨ k=85925 ∨ k=171850 ∨ k=343710 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (d u)
      · rfl
      · exact False.elim (e u)
      · exact False.elim (f u)
      · exact False.elim (g u)
      · exact False.elim (h u)
    · rintro rfl
      exact ⟨by decide,t,by decide⟩

end IMark.Long.FirstEvent14.Interlace
