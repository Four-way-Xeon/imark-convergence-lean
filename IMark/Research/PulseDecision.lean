import IMark.Research.PulseReset

/-!
# A uniform decision given any period of the sampled tail

An arbitrary positive period of the tail is enough, even when the
threshold is unknown. The positive branch has a bound linear in
that very period. More generally only the first four samples need
to recur along a complete progression.

The input periodicity is an infinite hypothesis. This module does
not assume or establish it for either actual sample sequence.
-/

namespace IMark.Long.Pulse

open Rank GrowthSquare
open ScaleChange (offset Rare)

variable {u v n p N d : Nat}

/-- A common return period for the first four positive samples. -/
def Four (u p : Nat) := ∀ m q, 1 ≤ q → q ≤ 4 →
  (Rare u q ↔ Rare u (p*m+q))

theorem Four.returns (h : Four u p) (m : Nat) : Returns u (p*m) := by
  intro a q ok
  obtain ⟨_,_,lo,hi⟩ := test_limits ok
  rw [Nat.mul_left_comm a p]
  exact h _ _ lo hi

theorem Four.frequent (h : Four u p) (hp : 0 < p) : Frequent u p := by
  intro A
  by_cases low : A = 0
  · exact ⟨p*0,by omega,by omega,h.returns 0⟩
  let k := (A-1)/p
  have eq := Nat.mod_add_div (A-1) p
  have lt := Nat.mod_lt (A-1) hp
  refine ⟨p*(k+1),?_,?_,h.returns _⟩ <;> rw [Nat.mul_succ] <;> unfold k <;> omega

theorem Four.uniform (g : Star u v) (hp : 0 < p) (h : Four u p) :
    PaperBound u v (budget u p) := (h.frequent hp).uniform g

theorem Pure.four (hp : 0 < p) (h : Pure u p) : Four u p := by
  have start : Tail u p 1 := ⟨hp,h⟩
  intro m q lo _
  rw [Nat.add_comm _ q]
  exact start.repeat lo (Nat.dvd_mul_right p m)

theorem Pure.uniform (g : Star u v) (hp : 0 < p) (h : Pure u p) :
    PaperBound u v (budget u p) := (h.four hp).uniform g hp

private theorem of_bound (g : Star u v) (b : ∃ c, PaperBound u v c) : Pointwise u v := by
  obtain ⟨_,bound⟩ := b
  exact (Stars.pointwise_iff_tests g).mpr (Stars.uniform_needs_five g bound)

theorem Tail.bound_iff (h : Tail u p N) (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ Pure u p := by
  rw [← h.pointwise_iff_pure g]
  exact ⟨of_bound g,fun pw => ⟨_,((h.pointwise_iff_pure g).mp pw).uniform g h.pos⟩⟩

theorem Tail.linear_iff (h : Tail u p N) (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ PaperBound u v (budget u p) :=
  ⟨fun b => ((h.bound_iff g).mp b).uniform g h.pos,fun b => ⟨_,b⟩⟩

theorem Tail.four_iff (h : Tail u p N) (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ Four u p :=
  ⟨fun b => ((h.bound_iff g).mp b).four h.pos,fun r => ⟨_,r.uniform g h.pos⟩⟩

theorem Tail.one_test (h : Tail u p N) (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ Rare u (p*(N+100)+(2-u)) :=
  (h.bound_iff g).trans ((h.pointwise_iff_pure g).symm.trans (h.criterion g))

theorem Tail.uniform_iff_pointwise (h : Tail u p N) (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ Pointwise u v :=
  (h.bound_iff g).trans (h.pointwise_iff_pure g).symm

theorem Tail.decision (h : Tail u p N) (g : Star u v) :
    (PaperBound u v (budget u p) ∧ Pure u p ∧ Pointwise u v) ∨
    ((¬ ∃ c, PaperBound u v c) ∧ ¬ Pointwise u v ∧ ∀ n, N ≤ n → ¬ Rare u n) := by
  rcases h.dichotomy g with ⟨pw,pure,_⟩|⟨no,dry,_⟩
  · exact Or.inl ⟨pure.uniform g h.pos,pure,pw⟩
  exact Or.inr ⟨fun b => no (of_bound g b),no,dry⟩

/-- A pointwise convergent game without a uniform bound cannot
even have eventual periodicity of its single sampled bit. -/
theorem no_period (g : Star u v) (pw : Pointwise u v) (no : ¬ ∃ c, PaperBound u v c) :
    ∀ p N, ¬ Tail u p N := fun _ _ h => no ((h.uniform_iff_pointwise g).mpr pw)

private theorem copied (a : Copy u 128 (30*n)) {q : Nat}
    (lo : 1 ≤ q) (hi : q ≤ 4) : Rare u q ↔ Rare u (n+q) := by
  have eq := a (30*q-offset u) (by unfold offset; omega) (by omega)
  rw [show 30*n+(30*q-offset u) = 30*(n+q)-offset u by unfold offset; omega] at eq
  unfold Rare ScaleChange.Bit
  split
  · exact eq.symm
  exact not_congr eq.symm

theorem SeedLine.four (h : SeedLine u d) (g : u = 1 ∨ u = 2) (hd : 0 < d) :
    Four u (46656*d) := by
  intro m q lo hi
  by_cases zero : m = 0
  · simp [zero]
  have hm : 0 < m := by omega
  have px : 0 < 30*(d*m) := Nat.mul_pos (by decide) (Nat.mul_pos hd hm)
  have a := grow (K := 5) g px (h.every hm 7) (i := 6) (j := 6)
    (by decide) (by decide) (by decide) (by decide)
  rw [show place (30*(d*m)) 6 6 = 30*(46656*d*m) by
    change 46656*(30*(d*m)) = _
    ac_rfl] at a
  exact copied a lo hi

theorem SeedLine.uniform (h : SeedLine u d) (g : Star u v) (hd : 0 < d) :
    PaperBound u v (budget u (46656*d)) :=
  (h.four (by unfold Star at g; omega) hd).uniform g (by omega)

end IMark.Long.Pulse
