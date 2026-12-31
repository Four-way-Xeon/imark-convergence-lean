import IMark.Research.TernaryBand
import IMark.Research.FiveTest

/-!
# Stopping a run of true zeros on a ternary band
-/

namespace IMark.Long.Mantissa

open Rank OffsetGrid Tracks IMark.Ternary

variable {u v a b r t m : Nat}

theorem no_triple (u v : Nat) (n : Nat) (hn : 0 < n) (hz : center u v n) :
    ¬ center u v (3*n) := by
  unfold center at *
  intro h
  rw [show 5*(3*n) = 3*(5*n) by omega] at h
  exact quotient_ne (Or.inr rfl) (by omega) h hz

/-- When the half-scale centre is nonzero, stopping requires a zero
at the exact third. -/
theorem end_of_run (g : Star u v) (hr : 0 < r)
    (localHalf : ClearHalf u v r (m+1))
    (hp : center u v m) (hn : ¬ center u v (m+1)) :
    3 ∣ m+1 ∧ center u v ((m+1)/3) := by
  have eq : u+v = 5 := by unfold Star at g; omega
  have next := (real_step g.pos.1 g.pos.2 hp).2.2
  rw [eq, show 5*m+5 = 5*(m+1) by omega] at next
  have hit : 0 ∈ divValues u v (5*(m+1)) :=
    Classical.byContradiction fun e => hn (next.mpr e)
  rcases gate_cases hit with ⟨hd,hz⟩ | ⟨hd,hz⟩
  · have h := weight_pos.mp (Nat.lt_of_lt_of_le hr
      (localHalf.2 ((m+1)/2) (by omega) (by omega)))
    rw [show 5*(m+1)/2 = 5*((m+1)/2) by omega] at hz
    exact (h hz).elim
  · rw [show 5*(m+1)/3 = 5*((m+1)/3) by omega] at hz
    exact ⟨by omega,hz⟩

theorem Band.stop (g : Star u v) (hr : 0 < r) (h : Band u v r a b)
    (hl : a*3^t ≤ m) (hu : m+1 ≤ b*3^t)
    (hp : center u v m) (hn : ¬ center u v (m+1)) :
    3 ∣ m+1 ∧ center u v ((m+1)/3) :=
  end_of_run g hr (h t (m+1) (by omega) hu) hp hn

theorem pointwise_iff_infinite (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N ≤ m ∧ center u v m := by
  rw [Stars.pointwise_iff_five g]
  constructor
  · intro h N
    obtain ⟨n,hn,⟨k,rfl⟩,hz⟩ := h (5*N)
    exact ⟨k,by omega,hz⟩
  · intro h N
    obtain ⟨m,hm,hz⟩ := h N
    exact ⟨5*m,by omega,Nat.dvd_mul_right 5 m,hz⟩

theorem pointwise_of_interior (g : Star u v)
    (h : Interior (center u v)) : Pointwise u v :=
  (pointwise_iff_infinite g).mpr (infinite_of_interior h)

end IMark.Long.Mantissa
