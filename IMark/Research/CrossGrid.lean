import IMark.Research.CrossSamples
import IMark.Research.GrowthSamples
import IMark.Research.ShiftCoverCount

/-!
# Smooth squares read through a single common winning bit

Signal u v x reads the common winning bit at x+u and x+v.
A quiet square is equivalent to unbounded projection weights
when such squares exist at every size. As a consequence the
unbounded-weight obstruction, the pointwise criterion and the
lower-density criterion can all use the same one-bit sequence.
-/

namespace IMark.Long.Cross
open Rank Tracks GrowthSquare MultipleDensity ShiftCover

variable {u v c D N : Nat}

theorem silent_iff (g : Star u v) :
    Thick (fun x => ¬ Signal u v x) ↔ OffsetGrid.Unbounded u v := by
  constructor
  · intro quiet
    apply unbounded_of_either g
    apply quiet.mono
    intro x h
    by_cases z : value u v (x+u) = 0
    · exact .inl z
    exact .inr (Classical.byContradiction fun w => h (signal_on g z w))
  intro high
  apply ((ordinary_iff g).mpr high 4).mono
  intro x ok
  unfold Star at g
  exact signal_off g ((ok u (by omega)).mpr (by omega)) ((ok v (by omega)).mpr (by omega))

theorem cover_iff (g : Star u v) :
    (∃ M, Cover (Signal u v) M) ↔ ¬ OffsetGrid.Unbounded u v := by
  rw [← silent_iff g]
  constructor
  · rintro ⟨M,hit⟩ h
    obtain ⟨x,hx,sq⟩ := h (M+1)
    obtain ⟨i,j,bound,w⟩ := hit x hx
    obtain ⟨hi,hj⟩ := exponents bound
    exact sq i j (by omega) (by omega) w
  intro no
  obtain ⟨K,miss⟩ := Classical.not_forall.mp no
  refine ⟨6^K,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro none
  refine miss ⟨x,hx,?_⟩
  intro i j hi hj signal
  have bound := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hi))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt hj))
  rw [← Nat.mul_pow] at bound
  exact none ⟨i,j,bound,signal⟩

theorem cover (g : Star u v) (bound : PaperBound u v c) :
    Cover (Signal u v) (2*(scale v c)^2) := by
  obtain ⟨a,b,cap,box⟩ := small_rectangle g.pos.1 g.pos.2 (by unfold Star at g; omega) bound
  intro x hx
  obtain ⟨i,hi,j,hj,z⟩ := box x hx
  rw [Nat.mul_comm x] at z
  have le := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
    (Nat.pow_le_pow_right (by decide : 0 < 3) hj)
  exact ⟨i,j,Nat.le_trans le cap,
    signal_on g (add_u_ne g.pos.1 z) (add_v_ne (Nat.lt_trans g.pos.1 g.pos.2) z)⟩

/-- The denominator is independent of the progression step D. -/
theorem signal_count (g : Star u v) (bound : PaperBound u v c) (hd : 0 < D) (N : Nat) :
    N/(6*(scale v c)^2) ≤ ShiftCover.count (Signal u v) D N := by
  rw [show 6*(scale v c)^2 = 2*(scale v c)^2*3 by rw [show 6=2*3 by decide]; ac_rfl]
  exact (cover g bound).count hd N

theorem silent_consequences (g : Star u v) (quiet : Thick (fun x => ¬ Signal u v x)) :
    (¬ ∃ c, PaperBound u v c) ∧
    (∀ W, W^2 ≤ 540^2 * Complexity.factorCount u v W) ∧
    ∀ b, 1 < b → ¬ Complexity.Automatic b (value u v) :=
  GrowthWeight.unbounded_consequences g ((silent_iff g).mp quiet)

end IMark.Long.Cross
