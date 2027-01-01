import IMark.Research.Cascade23Adjacent

/-!
# A quadratic budget for the finite alternative in the {2,3} game

Choose K with 3^(2K) just above the required separation length.
The scale 3^(2K+7) both aligns the neighbouring anchors and supports
the ordinary half-row wing throughout the paired propagation.
The total cost is at most a constant times the square of this scale.
-/

namespace IMark.Long.Cascade

open Mantissa

namespace Quadratic23

open Paired23 PairedSpread23
open Finite23 (P span power Seed)

variable {x y H K t j n k : Nat}

/-- A common exponent for both the spacing and the number of levels. -/
structure Chain (H K : Nat) : Prop where
  pos : 0 < H
  ready : 81000000 ≤ rad (2*K+7)
  aligned : 2*3^(2*K+7) ∣ H
  zones : ∀ j, j ≤ 2*K+7 → Waves23.Zone (5*(H*3^j/2)) (rad (2*K+7))
  active : ∀ j, j ≤ 2*K+7 → Active (5*H*3^j)

private theorem regular (z : Waves23.Zone x (rad (2*K+7))) (dv : 3^(2*K+7) ∣ x)
    (lo : x+35 ≤ y) (hi : y+5 < x+3^(2*K+7)) (d : 5 ∣ y) (dx : 5 ∣ x) : Pair y := by
  apply Waves23.regular (k := 2*K+7)
  · unfold rad at z
    exact z.sub (by omega) (by omega) (by omega)
  rintro ⟨_,⟨a,rfl⟩,l,r⟩
  obtain ⟨b,rfl⟩ := dv
  by_cases ab : a ≤ b
  · have := Nat.mul_le_mul_left (3^(2*K+7)) ab
    omega
  have v := Nat.mul_le_mul_left (3^(2*K+7)) (show b+1 ≤ a by omega)
  rw [Nat.mul_succ] at v
  omega

namespace Chain

variable (s : Chain H K)
include s

theorem align (t : Nat) : 2*3^(2*K+7) ∣ H*3^t :=
  Nat.dvd_mul_right_of_dvd s.aligned _

theorem seven (t : Nat) : 2*3^7 ∣ H*3^t :=
  Nat.dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))) (s.align t)

theorem large (t : Nat) : 4374 ≤ H*3^t :=
  Nat.le_of_dvd (Nat.mul_pos s.pos (Nat.pow_pos (by decide))) (s.seven t)

theorem forced (lo : 4 ≤ t) (hi : t ≤ 2*K+7) : ∃ p, Forced (5*H*3^t) p := by
  have big := s.large t
  have dv := s.seven t
  have dx : 10*3^7 ∣ 5*H*3^t := by
    rw [Nat.mul_assoc]
    omega
  have cut : 81000000 ≤ rad (2*K+7) := s.ready
  have z := (s.zones t hi).trim cut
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
theorem wing (hi : t ≤ 2*K+7) (hj : j ≤ 2*K+1)
    (lo : 5*H*3^t/2+35 ≤ y) (up : y+5 ≤ 5*H*3^t/2+300*3^j) (hd : 5 ∣ y) :
    Pair y := by
  have even := s.seven t
  have div : 3^(2*K+7) ∣ H*3^t/2 := Nat.dvd_div_of_mul_dvd (s.align t)
  have edge : 300*3^j < 3^(2*K+7) := by
    have w := power (by omega : j+6 ≤ 2*K+7)
    rw [Nat.pow_add] at w
    have p : 0 < 3^j := Nat.pow_pos (by decide)
    omega
  rw [Nat.mul_assoc] at lo up
  exact regular (s.zones _ hi) (Nat.dvd_mul_left_of_dvd div 5) (by omega) (by omega) hd
    (Nat.dvd_mul_right _ _)

theorem seed (lo : 4 ≤ t) (hi : t ≤ 5) (hz : Z (5*H*3^t)) : Seed (H*3^t) K := by
  obtain ⟨p,force⟩ := s.forced lo (by omega)
  obtain ⟨a,b⟩ := force.double hz
  refine ⟨by rw [← Nat.mul_assoc]; exact force.at29,
    by rw [← Nat.mul_assoc 5]; exact a,by rw [← Nat.mul_assoc 5]; exact b,?_⟩
  intro j hj
  have bound : t+(j+1) ≤ 2*K+7 := by omega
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
  obtain ⟨_,p⟩ := s.forced (by decide : 4 ≤ 5) (by omega)
  rcases p.either with z|z
  · exact ⟨5,by decide,by decide,s.seed (by decide) (by decide) z⟩
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 3)] at z
  exact ⟨4,by decide,by decide,s.seed (by decide) (by decide) z⟩

end Chain

theorem Band.impossible (s : Band n k (2*K+7)) (reserve : span k ≤ 3^(2*K)) : False := by
  obtain ⟨H,hp,hd,close⟩ := s.climb
  have high : 3^(2*K+7) = 3^(2*K)*2187 := Nat.pow_add 3 (2*K) 7
  have many : 200000000000000 ≤ span k := by
    have := s.enough
    unfold span at *
    omega
  have chain : Chain H K := by
    refine ⟨hp,by unfold rad;omega,hd,?_,fun j hj => (close j hj).2⟩
    intro j hj
    have c := (close j hj).1
    exact s.zone (by omega : 2*K+7-j ≤ 2*K+7) (by unfold Near at *;omega)
  obtain ⟨t,lo,hi,p⟩ := chain.start
  let j := t+(2*K+2)
  let h := 2*K+7-j
  let x := (2*(H*3^t)+12)*3^(2*K+2)
  have top : j ≤ 2*K+7 := by unfold j;omega
  have near : Near (H*3^j) (n/3^h) (4*span k) := (close j top).1
  have eq : x = 2*(H*3^j)+12*3^(2*K+2) := by
    unfold x j
    rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc H,← Nat.pow_add]
  have upper : Near x (2*(n/3^h)) (3^(2*K+7)) := by
    rw [Nat.pow_add 3 (2*K) 2] at eq
    unfold Near at *
    omega
  obtain ⟨y,a,b,no⟩ := s.gap 2 (.inr rfl) h (by unfold h;omega) x upper
  have more := power (by omega : 2*K ≤ 2*K+1)
  have hit : P (x+(y-x)) := p.spread (by omega)
  rw [Nat.add_sub_of_le a] at hit
  exact no y (Nat.le_refl _) (by omega) hit

theorem bracket (x : Nat) (hx : 1 ≤ x) :
    ∃ K : Nat, x ≤ 3^(2*K) ∧ 3^(2*K) ≤ 9*x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases z : x=0
    · subst x
      exact ⟨0,by decide⟩
    obtain ⟨K,lo,hi⟩ := ih (by omega)
    by_cases ok : x+1 ≤ 3^(2*K)
    · exact ⟨K,ok,by omega⟩
    exact ⟨K+1,by rw [Nat.mul_succ,Nat.pow_add 3 (2*K) 2];omega⟩

end Quadratic23

/-- Each dyadic factor or common crowd factor is measured before
division. Here the budget grows quadratically in the crowd size. -/
theorem branch23_quadratic {n k B : Nat} (hk : 1 ≤ k)
    (budget : 1000000*(19683*200000000000000*k)^2 ≤ B)
    (large : B ≤ n) (hit : center 2 3 n) :
    Back (center 2 3) n B ∨ Crowd (center 2 3) n k B := by
  obtain ⟨K,lo,hi⟩ := Quadratic23.bracket (Finite23.span k) (by unfold Finite23.span;omega)
  have eq : 3^(2*K+7)=3^(2*K)*2187 := Nat.pow_add 3 (2*K) 7
  have bound : 1000000*(3^(2*K+7))^2 ≤ B := by
    apply Nat.le_trans _ budget
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by unfold Finite23.span at hi;omega) _
  by_cases back : Back (center 2 3) n B
  · exact .inl back
  right
  apply Classical.byContradiction
  intro none
  exact (Quadratic23.band large hit hk (by omega) bound back none).impossible lo

end IMark.Long.Cascade
