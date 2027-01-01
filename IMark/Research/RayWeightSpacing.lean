import IMark.Research.RayWeightChoose

/-!
# A quadratic threshold for sparse numerical separation

A weight of order n² produces a whole interval in which any repeat
at a positive distance less than n² divisible by 30 has a numerical
mismatch in the next 450n positions. The two outputs are 1 and 2,
and their positions are in the heavy column modulo five.
-/

namespace IMark.Long.OffsetGrid.WeightPair

open Rank GrowthWeight GrowthBits

variable {u v n x y H a D k : Nat}

def Large (u v a n : Nat) :=
  ∀ m, a ≤ m → m ≤ a+500*n^2 → m%5=a%5 → Zone u v m (120000000*n^2)

theorem large (g : Star u v) (hn : 0 < n)
    (high : 400000000*n^2 ≤ weight u v x) :
    ∃ a, 0 < a ∧ a%5=x%5 ∧ a+500*n^2 < x ∧ Large u v a n := by
  have sq := Nat.pow_pos (n := 2) hn
  let r := 130000000*n^2
  have h := zone_of_weight (x := x) (r := r) g (by unfold r;omega)
  have l := h.left
  refine ⟨x-5*r,by omega,by unfold r at *;omega,by unfold r at *;omega,?_⟩
  intro m low cap rem
  exact h.sub (by unfold r at *;omega) (by unfold r at *;omega) rem

private theorem fits (scale : 3^k ≤ 960*D) (cap : D ≤ 3*n) :
    D*radius k ≤ 120000000*n^2 := by
  have h : radius k ≤ 13001*(960*(3*n)) := by unfold radius;omega
  apply Nat.le_trans (Nat.mul_le_mul cap h)
  have e : 3*n*(13001*(960*(3*n)))=(3*(13001*(960*3)))*n^2 := by
    rw [Nat.pow_two]
    ac_rfl
  rw [e]
  omega

private theorem localZone (room : Large u v a n) (hn : 0 < n)
    (scale : 3^k ≤ 960*D) (cap : D ≤ 3*n) (low : a ≤ x)
    (high : x ≤ a+2*n^2+150*D) (rem : x%5=a%5) : Zone u v x (D*radius k) := by
  have sq : n ≤ n^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_right n hn
  have h := room x low (by omega) rem
  have := fits scale cap
  exact h.sub (by omega) (by omega) rfl

/-- Either one of the two exact prime-power parts of H fits the width t. -/
def Thin (H t : Nat) :=
  ∃ p i z, (p=2 ∨ p=3) ∧ H=p^i*z ∧ ¬p ∣ z ∧ p^i ≤ t

/-- A finer form with a separate bound for the width of the search. -/
theorem separate_thin {t : Nat} (g : Star u v) (room : Large u v a n) (hn : 0 < n)
    (lo : a ≤ y) (hi : y ≤ a+n^2) (rem : y%5=a%5)
    (thin : Thin H t) (narrow : t ≤ n) (short : H < n^2) (dv : 30 ∣ H) :
    ∃ m, y < m ∧ m ≤ y+450*t ∧ m%5=a%5 ∧
      ((value u v m=1 ∧ value u v (m+H)=2) ∨
       (value u v m=2 ∧ value u v (m+H)=1)) := by
  obtain ⟨p,i,z,prime,prod,unit,small⟩ := thin
  let D := p^(i+1)
  have width : D ≤ 3*t := by
    unfold D
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul (by omega) small
  have cap : D ≤ 3*n := by omega
  have le : p^i ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
  have good : ¬5 ∣ D := by
    have cop : Nat.Coprime 5 p := by rcases prime with rfl|rfl <;> decide
    exact fun e => by have := (cop.pow_right (i+1)).eq_one_of_dvd e;omega
  have dp : 0 < D := Nat.pow_pos (by omega)
  obtain ⟨k,wide,near⟩ := next_power (by decide : 1 < 3) (by omega : 0 < 320*D)
  have scale : 3^k ≤ 960*D := by omega
  obtain ⟨r,core,left,right,res,one,two⟩ := safe_pair dp good wide y H
  have stamp : (D*r)%5=a%5 := res.trans rem
  have stamp' : (D*r+H)%5=a%5 := by omega
  have base := localZone room hn scale cap (by omega) (by omega) stamp
  have result := probe g prime (by unfold Core;omega : Core r) base one
  have other := localZone room hn scale cap (by omega) (by omega) stamp'
  have e : D*r+H=p^i*(p*r+z) := by
    unfold D
    rw [prod,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add]
  have inner : Zone u v (p^i*(p*r+z)) (p^i*radius k) := by
    rw [← e]
    have := Nat.mul_le_mul_right (radius k) le
    exact other.sub (by omega) (by omega) rfl
  have far : ¬ Near (3^k) (p^i) (p^i*(p*r+z)) := by
    rw [← e]
    exact fun bad => two (bad.grow le)
  have second := probe g prime (other_core prime (by omega) prod unit core) inner far
  refine ⟨D*r,left,by omega,stamp,?_⟩
  rw [result,e,second,shade]
  cases shade i <;> decide

/-- A pair at a prescribed distance inside any such large interval. -/
theorem separate (g : Star u v) (room : Large u v a n) (hn : 0 < n)
    (lo : a ≤ y) (hi : y ≤ a+n^2) (rem : y%5=a%5)
    (pos : 0 < H) (short : H < n^2) (dv : 30 ∣ H) :
    ∃ m, y < m ∧ m ≤ y+450*n ∧ m%5=a%5 ∧
      ((value u v m=1 ∧ value u v (m+H)=2) ∨
       (value u v m=2 ∧ value u v (m+H)=1)) := by
  exact separate_thin g room hn lo hi rem (short_factor pos short) (Nat.le_refl _) short dv

/-- Arbitrary observations distinguishing 1 from 2 inherit the separation. -/
theorem mismatch {f : Nat → Nat} (g : Star u v) (room : Large u v a n) (hn : 0 < n)
    (lo : a ≤ y) (hi : y ≤ a+n^2) (rem : y%5=a%5)
    (pos : 0 < H) (short : H < n^2) (dv : 30 ∣ H) (sep : f 1 ≠ f 2) :
    ∃ m, y < m ∧ m ≤ y+450*n ∧ m%5=a%5 ∧ f (value u v m) ≠ f (value u v (m+H)) := by
  obtain ⟨m,l,h,r,d⟩ := separate g room hn lo hi rem pos short dv
  refine ⟨m,l,h,r,?_⟩
  rcases d with ⟨z,w⟩|⟨z,w⟩
  · rw [z,w];exact sep
  rw [z,w];exact Ne.symm sep

end IMark.Long.OffsetGrid.WeightPair
