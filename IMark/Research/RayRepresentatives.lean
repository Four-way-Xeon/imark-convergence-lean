import IMark.Research.RayDirections
import IMark.Research.OutcomeSlope

/-!
# From genuine exceptional zeros to representatives of ternary rays

The representative has coefficient 5 in the first game and 10 in
the second. In the latter, a right exception costs an extra factor
two. All translations have size at most eleven.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Cascade Rank

variable {u v b n x y q r U : Nat} {P : Nat → Prop}

def Seed (P : Nat → Prop) (b q : Nat) : Prop := b ≤ q ∧ q < 3*b ∧ P q

def Source (P : Nat → Prop) (U b y : Nat) : Prop :=
  ∃ q a k : Nat, Seed P b q ∧ a ≤ 1 ∧ Near y ((2^a*3^k)*(U*q)) 11

def Origin (x z : Nat) : Prop :=
  ∃ w j k : Nat, w ≤ 8 ∧ Near (3^j*x) ((2^w*3^k)*z) (3^j*margin)

theorem Origin.rep (h : Origin x q) : Rep x q := by
  obtain ⟨w,j,k,hw,e⟩ := h
  exact ⟨0,w,j,k,by decide,hw,by simpa using e⟩

theorem Origin.quad (h : Origin x (U*q)) {t : Nat} (eq : 4*q = r*3^t) :
    Rep x (U*r) := by
  obtain ⟨w,j,k,hw,e⟩ := h
  refine ⟨2,w,j,k+t,by decide,hw,?_⟩
  have h' := e.mul 4
  have re : 4*((2^w*3^k)*(U*q)) = (2^w*3^(k+t))*(U*r) := by
    rw [Nat.pow_add]
    calc
      _ = 2^w*3^k*U*(4*q) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  rw [re, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4 (3^j) margin] at h'
  exact h'

theorem source14 (h : Phase14.Tail.Law b) (hi : 100*b+100 ≤ y)
    (he : extra 1 4 y) : Source Phase14.Tail.event 5 b y := by
  obtain ⟨hn,hz⟩ := he
  unfold Matching.Ideal at hn
  have off : y%5 ≠ 0 := by
    intro eq
    apply h.center (y/5) (by omega)
    rwa [show 5*(y/5) = y by omega]
  have no : y%5 ≠ 2 := by
    intro eq
    apply h.right_off (y/5) (by omega)
    unfold Phase14.Tail.mirror
    rwa [show 5*(y/5)+2 = y by omega]
  have ev : Phase14.Tail.event ((y+2)/5) := by
    unfold Phase14.Tail.event
    rwa [show 5*((y+2)/5)-2 = y by omega]
  obtain ⟨q,k,lb,ub,e,eq⟩ := (h.ray (by omega)).mp ev
  refine ⟨q,0,k,⟨lb,ub,e⟩,by decide,?_⟩
  rw [Nat.pow_zero,Nat.one_mul,Nat.mul_left_comm, Nat.mul_comm (3^k),← eq]
  unfold Near
  omega

private theorem left23 (h : Rays.Law b) (hn : 2*b ≤ n) (hl : Waves23.L (5*n)) :
    Rays.event (n/2) := by
  by_cases hd : 2 ∣ n
  · unfold Rays.event
    rwa [show 10*(n/2) = 5*n by omega]
  have hs := h.odd (n/2) (by omega)
  rw [show 10*(n/2)+5 = 5*n by omega] at hs
  exact (hs.mp hl).1

theorem source23 (h : Rays.Law b) (hi : 100*b+100 ≤ y)
    (he : extra 2 3 y) : Source Rays.event 10 b y := by
  obtain ⟨hn,hz⟩ := he
  unfold Matching.Ideal at hn
  have off : y%5 ≠ 0 := by
    intro eq
    apply h.center (y/5) (by omega)
    rwa [show 5*(y/5) = y by omega]
  by_cases eq : y%5 = 1
  · have right : Waves23.R (5*(y/5)) := by
      unfold Waves23.R
      rwa [show 5*(y/5)+1 = y by omega]
    obtain ⟨d,hl⟩ := (h.right _ (by omega)).mp right
    have ev := left23 h (by omega) hl
    obtain ⟨q,k,lb,ub,e,heq⟩ := (h.ray (by omega)).mp ev
    refine ⟨q,1,k,⟨lb,ub,e⟩,by decide,?_⟩
    rw [Nat.pow_one,Nat.mul_assoc 2,Nat.mul_left_comm (3^k),Nat.mul_comm (3^k),← heq]
    unfold Near
    omega
  have left : Waves23.L (5*((y+1)/5)) := by
    change value 2 3 (5*((y+1)/5)-1) = 0
    rwa [show 5*((y+1)/5)-1 = y by omega]
  have ev := left23 h (by omega) left
  obtain ⟨q,k,lb,ub,e,heq⟩ := (h.ray (by omega)).mp ev
  refine ⟨q,0,k,⟨lb,ub,e⟩,by decide,?_⟩
  rw [Nat.pow_zero,Nat.one_mul,Nat.mul_left_comm,Nat.mul_comm (3^k),← heq]
  unfold Near
  omega

theorem detect (g : Star u v)
    (f : ∀ {y}, 100*b+100 ≤ y → extra u v y → Source P U b y)
    (hx : start ≤ x) (he : extra u v x) :
    ∃ q, Seed P b q ∧ Origin x (U*q) := by
  obtain ⟨y,w,j,lo,_,ey,hw,hi,bot⟩ := transport g x (x+100*b+100) hx (by omega) he
  obtain ⟨q,a,k,seed,ha,near⟩ := f (by omega) ey
  rw [Nat.mul_add] at hi
  have s : Near (3^j*x) (2^w*y) (3^j*error) := ⟨bot,hi⟩
  have t := s.trans (near.mul (2^w))
  rw [← Nat.mul_assoc (2^w) _ (U*q),← Nat.mul_assoc (2^w),← Nat.pow_add] at t
  refine ⟨q,seed,w+a,j,k,by omega,t.widen ?_⟩
  have up := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have pos := Nat.pow_pos (n := j) (by decide : 0 < 3)
  unfold error margin
  omega

end IMark.Long.OutcomeLoss.Direction
