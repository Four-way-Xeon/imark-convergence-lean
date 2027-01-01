import IMark.Research.RayWeightAccuracy
import IMark.Research.RayWeightRoot

/-!
# Bounded gaps between numerical prediction errors after a last centre

The long comparison word can be placed within bounded distance to the
left of *any* sufficiently large weight. If pointwise convergence fails,
all sufficiently late multiples of five have large weight. A common gap
bound then works on this progression simultaneously for every predictor
of fixed base and size distinguishing values one and two.
-/

namespace IMark.Long.OffsetGrid.WeightAccuracy

open Rank GrowthWeight GrowthBits Complexity IMark.Pair

variable {u v b N n L x : Nat} {f F : Nat → Nat}

/-- Local placement of the comparison word. The distance and threshold
depend only on its length. -/
theorem nearby (g : Star u v) (hl : 0 < L) :
    ∃ C K, ∀ x, K ≤ weight u v x → ∃ a, x < a+C ∧
      5*L < a ∧ a+5*L < x ∧ a%5 = x%5 ∧
      ∀ t, 0 < t → t ≤ L → value u v (a+5*t) = symbol (bit (a+t)) := by
  obtain ⟨p,hp,_⟩ := next_power (by decide : 1 < 2) hl
  obtain ⟨q,hq,_⟩ := next_power (by decide : 1 < 3) hl
  let D := 2^p*3^q
  have pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have cop : Nat.Coprime 5 D := ((by decide : Nat.Coprime 5 2).pow_right p).mul_right
    ((by decide : Nat.Coprime 5 3).pow_right q)
  have good : ¬ 5 ∣ D := fun hd => by have := cop.eq_one_of_dvd hd;omega
  obtain ⟨j,size,_⟩ := next_power (by decide : 1 < 3)
    (show 0 < 2*(D*104+5*L)+30 by omega)
  let R := D*GrowthWeight.radius L j+D*(5*3^j+104)+L+1
  refine ⟨5*R,3*R+13,?_⟩
  intro x high
  have z := zone_of_weight g high
  have left := z.left
  obtain ⟨B,frame,lo,hi,res⟩ := choose_base (x-5*R) good pos size
  have sub : Zone u v (D*B) (D*GrowthWeight.radius L j) :=
    z.sub (by unfold R at *;omega) (by unfold R at *;omega) res
  refine ⟨D*B,by omega,by unfold R at *;omega,by unfold R at *;omega,by omega,?_⟩
  intro t ht le
  exact frame.exact g sub pos (Nat.le_refl D) ht le rfl (by omega) (by omega)

/-- A window with no error is impossible near a sufficiently high
weight, with parameters uniform over the predictor and the colouring. -/
theorem local_error (g : Star u v) (hb : 1 < b) (N : Nat) :
    ∃ C K, ∀ x, K ≤ weight u v x → ∀ F f : Nat → Nat, DigitMachine b N F → f 1 ≠ f 2 →
      ∃ z, z < x ∧ x < z+C ∧ z%5=x%5 ∧ F z ≠ f (value u v z) := by
  let n := scale b N
  have pos : 0 < n := Nat.succ_pos _
  obtain ⟨C,K,place⟩ := nearby g (show 0 < span n by unfold span;omega)
  refine ⟨C,K,?_⟩
  intro x high F f M sep
  obtain ⟨a,left,large,right,tag,word⟩ := place x high
  obtain ⟨t,ht,le,bad⟩ := mismatch M hb sep (rfl : n=scale b N)
    (a := a) (by unfold span at large;omega) a
  refine ⟨a+5*t,by omega,by omega,by omega,?_⟩
  rw [word t ht le]
  exact bad

/-- On failure, the error set is syndetic even when restricted to the
multiples of five. The gap and onset do not depend on the machine or
the output coding once its input base and state count are specified. -/
theorem frequent (g : Star u v) (fail : ¬ Pointwise u v) (hb : 1 < b) (N : Nat) :
    ∃ C A, ∀ F f : Nat → Nat, DigitMachine b N F → f 1 ≠ f 2 →
      ∀ y, A ≤ y → ∃ z, y < z ∧ z ≤ y+C ∧ 5 ∣ z ∧ F z ≠ f (value u v z) := by
  obtain ⟨L,last⟩ := (lastCenter_iff g).mpr fail
  obtain ⟨C,K,bad⟩ := local_error g hb N
  refine ⟨C+5,(2*K+1)*L,?_⟩
  intro F f M sep y late
  let x := 5*((y+C)/5+1)
  have high : K ≤ weight u v x := by
    have bound := tail_lower last.size last.last (Nat.dvd_mul_right 5 ((y+C)/5+1))
    change x ≤ (2*weight u v x+1)*L at bound
    apply Nat.le_of_not_gt
    intro low
    have strict := Nat.mul_lt_mul_of_pos_right
      (show 2*weight u v x+1 < 2*K+1 by omega) (show 0 < L by have := last.size;omega)
    have := Nat.lt_mul_div_succ (y+C) (by decide : 0 < 5)
    change y+C < x at this
    omega
  obtain ⟨z,lo,hi,tag,wrong⟩ := bad x high F f M sep
  unfold x at *
  exact ⟨z,by omega,by omega,by omega,wrong⟩

/-- Arbitrarily long, arbitrarily late stretches of even partial
numerical success on one progression suffice for pointwise convergence. -/
theorem pointwise_of_success (g : Star u v) (hb : 1 < b)
    (aut : Automatic b F) (sep : f 1 ≠ f 2)
    (good : ∀ A C, ∃ y, A ≤ y ∧ ∀ z, y < z → z ≤ y+C → 5 ∣ z → F z = f (value u v z)) :
    Pointwise u v := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨N,⟨M⟩⟩ := aut
  obtain ⟨C,A,miss⟩ := frequent g fail hb N
  obtain ⟨y,hy,success⟩ := good A C
  obtain ⟨z,l,r,d,bad⟩ := miss F f M sep y hy
  exact bad (success z l r d)

end IMark.Long.OffsetGrid.WeightAccuracy
