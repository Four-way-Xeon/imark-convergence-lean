import IMark.Research.Cascade23Rows
import IMark.Research.PairedProjection23
import IMark.Research.Paired23
import IMark.Research.PairedSpread23

/-!
# A finite starting configuration for paired propagation

The large common radius avoids an infinite-background assumption.
All points needed for the ordinary wing are strictly between two
successive multiples of 3^(5K).
-/

namespace IMark.Long.Cascade.Finite23

open Paired23 PairedSpread23

variable {x y w H K t j : Nat}

/-- Only the first 2K+2 layouts will be used. -/
structure Seed (H K : Nat) : Prop where
  at29 : Z (5*H+29)
  at59 : Z (2*(5*H)+59)
  at60 : Z (2*(5*H)+60)
  layout : ∀ j, j ≤ 2*K+1 → Layout (5*H*3^(j+1)) (axis H j) (3^j)

private theorem regular (z : Waves23.Zone x (radius K)) (dv : 3^(5*K) ∣ x)
    (lo : x+35 ≤ y) (hi : y+5 < x+3^(5*K)) (d : 5 ∣ y) (dx : 5 ∣ x) : Pair y := by
  apply Waves23.regular (k := 5*K)
  · unfold radius at z
    exact z.sub (by omega) (by omega) (by omega)
  rintro ⟨_,⟨a,rfl⟩,l,r⟩
  obtain ⟨b,rfl⟩ := dv
  by_cases ab : a ≤ b
  · have := Nat.mul_le_mul_left (3^(5*K)) ab
    omega
  have v := Nat.mul_le_mul_left (3^(5*K)) (show b+1 ≤ a by omega)
  rw [Nat.mul_succ] at v
  omega

namespace Rows

variable (s : Rows H K)
include s

theorem align (t : Nat) : 2*3^(5*K) ∣ H*3^t :=
  Nat.dvd_mul_right_of_dvd s.aligned _

theorem seven (t : Nat) : 2*3^7 ∣ H*3^t :=
  Nat.dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by have := s.high;omega))) (s.align t)

theorem large (t : Nat) : 4374 ≤ H*3^t :=
  Nat.le_of_dvd (Nat.mul_pos s.pos (Nat.pow_pos (by decide))) (s.seven t)

theorem forced (lo : 4 ≤ t) (hi : t ≤ 3*K) : ∃ p, Forced (5*H*3^t) p := by
  have big := s.large t
  have dv := s.seven t
  have dx : 10*3^7 ∣ 5*H*3^t := by
    rw [Nat.mul_assoc]
    omega
  have rad : 81000000 ≤ radius K := by
    have := power (by have := s.high;omega : 13 ≤ 5*K)
    unfold radius
    omega
  have z := (s.zones t hi).trim rad
  rw [show 5*(H*3^t/2)=5*H*3^t/2 by rw [Nat.mul_assoc];omega] at z
  obtain ⟨p,hp,ph⟩ := profiles dx z
  refine ⟨p,force (by omega) (by rw [Nat.mul_assoc];omega) hp ph ?_⟩
  intro j hj
  have eq : 5*H*3^t/3^j=5*H*3^(t-j) := by
    have e : 3^t = 3^(t-j)*3^j := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    rw [e,← Nat.mul_assoc,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  rw [eq]
  exact s.active _ (by omega)

/-- The anchor at the requested level and the one at half its
heap index have the exact power-of-three alignment. -/
theorem wing (hi : t ≤ 3*K) (hj : j ≤ 2*K+1)
    (lo : 5*H*3^t/2+35 ≤ y) (up : y+5 ≤ 5*H*3^t/2+300*3^j) (hd : 5 ∣ y) :
    Pair y := by
  have even := s.seven t
  have div : 3^(5*K) ∣ H*3^t/2 := Nat.dvd_div_of_mul_dvd (s.align t)
  have edge : 300*3^j < 3^(5*K) := by
    have w := Nat.le_trans (expand s.high j) (power (by have := s.high;omega : K+j ≤ 5*K))
    have p : 0 < 3^j := Nat.pow_pos (by decide)
    omega
  rw [Nat.mul_assoc] at lo up
  exact regular (s.zones _ hi) (Nat.dvd_mul_left_of_dvd div 5) (by omega) (by omega) hd
    (Nat.dvd_mul_right _ _)

theorem seed (lo : 4 ≤ t) (hi : t ≤ 5) (hz : Z (5*H*3^t)) : Seed (H*3^t) K := by
  have high := s.high
  obtain ⟨p,force⟩ := s.forced lo (by omega)
  obtain ⟨a,b⟩ := force.double hz
  refine ⟨by rw [← Nat.mul_assoc]; exact force.at29,
    by rw [← Nat.mul_assoc 5]; exact a,by rw [← Nat.mul_assoc 5]; exact b,?_⟩
  intro j hj
  have bound : t+(j+1) ≤ 3*K := by omega
  obtain ⟨_,h⟩ := s.forced (t := t+(j+1)) (by omega) bound
  have dv := s.seven (t+(j+1))
  have big := s.large (t+(j+1))
  have eq : 5*(H*3^t)*3^(j+1) = 5*H*3^(t+(j+1)) := by
    rw [Nat.pow_add 3 t (j+1),← Nat.mul_assoc,← Nat.mul_assoc]
  have axis_eq : axis (H*3^t) j = 5*(H*3^t)*3^(j+1)+90*3^j := by
    unfold axis
    rw [Nat.add_mul,Nat.pow_succ]
    omega
  rw [eq] at axis_eq ⊢
  refine ⟨by rw [Nat.mul_assoc];omega,by rw [Nat.mul_assoc];omega,Nat.pow_pos (by decide),
    axis_eq,?_,h.miss80,h.miss85⟩
  exact fun _ l u d => s.wing bound hj l u d

theorem start : ∃ t, 4 ≤ t ∧ t ≤ 5 ∧ Seed (H*3^t) K := by
  obtain ⟨_,p⟩ := s.forced (by decide : 4 ≤ 5) (by have := s.high;omega)
  rcases p.either with z|z
  · exact ⟨5,by decide,by decide,s.seed (by decide) (by decide) z⟩
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 3)] at z
  exact ⟨4,by decide,by decide,s.seed (by decide) (by decide) z⟩

end Rows
end IMark.Long.Cascade.Finite23
