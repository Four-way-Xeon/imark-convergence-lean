import IMark.Research.TernaryStack23
import IMark.Research.Paired23
import IMark.Research.PairedProjection23
import IMark.Research.PairedSpread23

/-!
# The paired exception fills an interval on alternate scales

A persistent sequence of hits near one common anchor falls into one
of the eight profiles. Five successive levels force a paired exception
on the half row. The propagation theorem then creates a whole interval
of losing multiples of five on alternate ternary scales.
-/

namespace IMark.Long.Mantissa

open IMark.Ternary Paired23

variable {H t : Nat}

theorem Stack.large (s : Stack H) (t : Nat) : 4374 ≤ H*3^t :=
  Nat.le_trans (Nat.le_of_dvd s.positive s.aligned)
    (Nat.le_mul_of_pos_right H (Nat.pow_pos (by decide)))

theorem Stack.divides (s : Stack H) (t : Nat) : 2*3^7 ∣ H*3^t :=
  Nat.dvd_mul_right_of_dvd s.aligned _

theorem Stack.forced (s : Stack H) (ht : 4 ≤ t) : ∃ p, Forced (5*H*3^t) p := by
  have lo := s.large t
  have dv := s.divides t
  have hx : 10*3^7 ∣ 5*H*3^t := by
    rw [Nat.mul_assoc]
    omega
  have hz := s.zones t (H*3^t) (Nat.le_refl _) (Nat.mul_le_mul_right _ (by omega))
  rw [show 5*(H*3^t/2) = 5*H*3^t/2 by rw [Nat.mul_assoc]; omega] at hz
  obtain ⟨p,hp,ph⟩ := profiles hx hz
  refine ⟨p,force (by omega) (by rw [Nat.mul_assoc]; omega) hp ph ?_⟩
  intro j hj
  have eq : 5*H*3^t/3^j = 5*H*3^(t-j) := by
    have he : 3^t = 3^(t-j)*3^j := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    rw [he,← Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  rw [eq]
  exact s.active _

theorem Stack.background (s : Stack H) (t : Nat) :
    PairedSpread23.Background (5*(H*3^t/2)) := by
  have dv := s.divides t
  refine ⟨by omega,?_⟩
  intro j n lo up hd
  obtain ⟨m,rfl⟩ := hd
  have lm := Nat.mul_le_mul_right (3^j) (show 5*(H*3^t) ≤ 2*(5*(H*3^t/2)) by omega)
  have um := Nat.mul_le_mul_right (3^j)
    (show 2*(5*(H*3^t/2)+100) ≤ 5*((H+100)*3^t) by
      have := Nat.pow_pos (n := t) (by decide : 0 < 3)
      rw [Nat.add_mul]; omega)
  rw [Nat.mul_assoc 5, Nat.mul_assoc 2] at lm
  rw [Nat.mul_assoc 2, Nat.mul_assoc 5] at um
  have z := s.zones (t+j) (2*m) (by rw [Nat.pow_add, ← Nat.mul_assoc]; omega)
    (by rw [Nat.pow_add, ← Nat.mul_assoc]; omega)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at z
  exact z.trim (by decide)

theorem Stack.pattern (s : Stack H) (ht : 4 ≤ t) (hz : value 2 3 (5*H*3^t) = 0) :
    PairedSpread23.Hypotheses (H*3^t) := by
  have hd := s.divides t
  have big := s.large t
  obtain ⟨p,hp⟩ := s.forced ht
  obtain ⟨z₁,z₂⟩ := hp.double hz
  have eq (j : Nat) : 5*(H*3^t)*3^j = 5*H*3^(t+j) := by
    rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  refine ⟨by omega,by omega,s.background t,?_,?_,?_,?_,?_⟩
  · rw [← Nat.mul_assoc]; exact hp.at29
  · rw [← Nat.mul_assoc 5]; exact z₁
  · rw [← Nat.mul_assoc 5]; exact z₂
  · intro j
    rw [eq]
    obtain ⟨_,h⟩ := s.forced (t := t+j) (by omega)
    exact h.miss80
  · intro j
    rw [eq]
    obtain ⟨_,h⟩ := s.forced (t := t+j) (by omega)
    exact h.miss85

theorem Stack.start (s : Stack H) : ∃ k, PairedSpread23.Hypotheses k := by
  obtain ⟨p,h⟩ := s.forced (t := 5) (by decide)
  rcases h.either with yes|yes
  · exact ⟨_,s.pattern (by decide : 4 ≤ 5) yes⟩
  · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 3)] at yes
    exact ⟨_,s.pattern (Nat.le_refl _) yes⟩

theorem Stack.interior (s : Stack H) : Interior (center 2 3) := by
  obtain ⟨k,h⟩ := s.start
  refine ⟨9*(2*k+12),9*(2*k+12)+3,by omega,by omega,?_⟩
  intro r l b hl _ hr N
  let j := N+r
  let e := 2*j-r
  have he : r+e = 2*j := by unfold e j; omega
  have left := Nat.mul_le_mul_right (3^e) (Nat.le_of_lt hl)
  have right := Nat.mul_le_mul_right (3^e) (Nat.le_of_lt hr)
  rw [Nat.mul_assoc, ← Nat.pow_add, he] at left right
  refine ⟨e,by unfold e j; omega,l*3^e,Nat.le_refl _,?_,?_⟩
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact PairedSpread23.spread h j _ left
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) right)

end IMark.Long.Mantissa
