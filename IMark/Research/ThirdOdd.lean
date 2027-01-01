import IMark.Research.ThirdOrbit

/-!
# The odd half of any column suffices

For nonmultiples of three the odd half of a progression with step
u+v never sees an exact division. Even zero positions reproduce on
that half. Either eventual constant outcome there is an obstruction.
-/

namespace IMark.Long.ThirdOrbit

open Tracks

variable {u v x b : Nat}

theorem odd_win (g : Game u v) (hx : ¬3 ∣ x) (odd : x%2 = 1)
    (h : ∃ b, ∀ k, b ≤ k → value u v (x+2*k*(u+v)) ≠ 0) : Win u v x := by
  obtain ⟨b,hb⟩ := h
  refine ⟨2*b,?_⟩
  intro k hk z
  by_cases e : k%2 = 0
  · exact hb (k/2) (by omega) (by rw [show 2*(k/2) = k by omega]; exact z)
  apply hb ((k+1)/2) (by omega)
  rw [show 2*((k+1)/2) = k+1 by omega,Nat.succ_mul k,← Nat.add_assoc]
  apply (real_step g.pos g.lt z).2.2.mpr
  intro block
  have hd := gate_dvd block
  rw [Nat.add_assoc,← Nat.succ_mul k,Nat.succ_eq_add_one k] at hd
  have safe := g.avoid hx (k+1)
  have mod := Nat.mul_mod (k+1) (u+v) 2
  rw [show (k+1)%2 = 0 by omega,Nat.zero_mul] at mod
  omega

theorem odd_lose (g : Game u v) (hx : ¬3 ∣ x) (odd : x%2 = 1)
    (h : ∃ b, ∀ k, b ≤ k → value u v (x+2*k*(u+v)) = 0) : Permanent u v := by
  obtain ⟨b,hb⟩ := h
  have du := g.du
  have dv := g.dv
  have parity := g.odd
  by_cases e : u%2 = 0
  · have w : Win u v (x+u) := by
      apply odd_win g (by omega) (by omega)
      exact ⟨b,fun k hk => by rw [Nat.add_right_comm]; exact add_u_ne g.pos (hb k hk)⟩
    exact w.obstruction g (by omega)
  have w : Win u v (x+v) := by
    apply odd_win g (by omega) (by omega)
    refine ⟨b,?_⟩
    intro k hk
    rw [Nat.add_right_comm]
    exact add_v_ne (Nat.lt_trans g.pos g.lt) (hb k hk)
  exact w.obstruction g (by omega)

end IMark.Long.ThirdOrbit
