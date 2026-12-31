import IMark.Research.FirstWindow23

/-!
# A ternary tower of aligned sources in the {2,3} game

An interval of fixed-radius zones at each ternary scale is enough.
The source descends by exact division by three. The radius is renewed
at each level, so no radius in the assumptions grows with the height.
-/

namespace IMark.Long.FirstEvent23

open Waves23

variable {a b t k m : Nat}

/-- Every descent uses a new zone at the matching lower-scale index. -/
theorem Source.tower (p : Source (5*m))
    (zones : ∀ t n : Nat, a*3^t ≤ n → n ≤ b*3^t → Zone (5*(n/2)) 81000000)
    (hl : a*3^t ≤ 2*m) (hr : 2*m ≤ b*3^t) : 3^(t+7) ∣ m := by
  induction t generalizing m with
  | zero =>
    have h := zones 0 (2*m) hl hr
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
    have hd := p.power (s := 7) (h.trim (by decide))
    exact ((show Nat.Coprime 3 5 by decide).pow_left 7).dvd_of_dvd_mul_left hd
  | succ t ih =>
    have h := zones (t+1) (2*m) hl hr
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
    obtain ⟨hd,hq⟩ := p.inherit (h.trim (by decide))
    rw [show 5*m/3 = 5*(m/3) by omega] at hq
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hl hr
    have hv := ih hq (by omega) (by omega)
    have hm : 3 ∣ m := by omega
    rw [show t+1+7 = t+7+1 by omega, Nat.pow_succ, Nat.mul_comm, ← Nat.mul_div_cancel' hm]
    exact Nat.mul_dvd_mul (Nat.dvd_refl 3) hv

/-- The 17-centre displacement is independent of the height. -/
theorem tower_strong
    (zones : ∀ t n : Nat, a*3^t ≤ n → n ≤ b*3^t → Zone (5*(n/2)) 81000000)
    (hl : a*3^t+17 ≤ k) (hr : k ≤ b*3^t)
    (prev : ∀ j : Nat, 1 ≤ j → j ≤ 2 → value 2 3 (5*(k-j)) ≠ 0)
    (hz : value 2 3 (5*k) = 0) :
    ∃ H, 2*3^(t+7) ∣ H ∧ H ≤ k ∧ k ≤ H+17 ∧ Source (5*(H/2)) := by
  have h := zones t k (by omega) hr
  obtain ⟨m,p,lo,hi⟩ := source (h.trim (by decide)) prev hz
  have hd := p.tower zones (t := t) (by omega) (by omega)
  refine ⟨2*m,Nat.mul_dvd_mul (Nat.dvd_refl 2) hd,lo,hi,?_⟩
  rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Interior form for use between two empty cuts. -/
theorem tower (_ha : 100 ≤ a)
    (zones : ∀ t n : Nat, a*3^t ≤ n → n ≤ b*3^t → Zone (5*(n/2)) 81000000)
    (hl : (a+50)*3^t ≤ k) (hr : k+50*3^t ≤ b*3^t)
    (prev : ∀ j : Nat, 1 ≤ j → j ≤ 2 → value 2 3 (5*(k-j)) ≠ 0)
    (hz : value 2 3 (5*k) = 0) : ∃ H, 2*3^(t+7) ∣ H ∧ H ≤ k ∧ k ≤ H+17 := by
  have hp : 0 < 3^t := Nat.pow_pos (by decide)
  rw [Nat.add_mul] at hl
  obtain ⟨H,hd,lo,hi,_⟩ := tower_strong zones (t := t) (by omega) (by omega) prev hz
  exact ⟨H,hd,lo,hi⟩

end IMark.Long.FirstEvent23
