import IMark.Research.CascadeCount

/-!
# A bounded range of distinct scales

Start at B = 3^k. Below 3B double the current scale. Otherwise
divide it by three. The first k steps are exact integer operations
and stay in [B,6B). No two scales coincide. With full windows at
all these scales, a difference of phase at the base survives every
step of the walk.
-/

namespace IMark.Long.Cascade.Band

open Rank Density PhaseDensity Change SlidingGrid

variable {u v k i j x y : Nat}

def scale (k : Nat) : Nat → Nat
  | 0 => 3^k
  | i+1 => if scale k i < 3*3^k then 2*scale k i else scale k i/3

private theorem shape (le : i ≤ k) :
    3^k ≤ scale k i ∧ scale k i < 6*3^k ∧
    ∃ a b : Nat, i+b=k+a ∧ scale k i = 2^a*3^b := by
  induction i with
  | zero =>
    have pos : 0 < 3^k := Nat.pow_pos (by decide)
    rw [scale]
    exact ⟨by omega,by omega,0,k,by omega,by simp⟩
  | succ i ih =>
    obtain ⟨lo,hi,a,b,eq,form⟩ := ih (by omega)
    rw [scale]
    split
    · refine ⟨by omega,by omega,a+1,b,by omega,?_⟩
      rw [form,Nat.pow_succ',Nat.mul_assoc]
    refine ⟨by omega,by omega,a,b-1,by omega,?_⟩
    have fac : 3^b = 3^(b-1)*3 := by
      rw [← Nat.pow_succ,show (b-1).succ=b by omega]
    rw [form,fac,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 3)]

theorem bounds (hi : i < k) : 3^k ≤ scale k i ∧ scale k i < 6*3^k :=
  ⟨(shape (Nat.le_of_lt hi)).1,(shape (Nat.le_of_lt hi)).2.1⟩

theorem next (hi : i < k) :
    scale k (i+1) = 2*scale k i ∨ scale k i = 3*scale k (i+1) := by
  obtain ⟨_,_,a,b,eq,form⟩ := shape (Nat.le_of_lt hi)
  rw [scale]
  split
  · exact .inl rfl
  right
  symm
  apply Nat.mul_div_cancel'
  rw [form]
  have dv : 3 ∣ 3^b := by simpa using Nat.pow_dvd_pow 3 (show 1 ≤ b by omega)
  exact Nat.dvd_mul_left_of_dvd dv _

theorem different (ij : i < j) (hj : j < k) : scale k i ≠ scale k j := by
  obtain ⟨_,_,a,b,ei,fi⟩ := shape (show i ≤ k by omega)
  obtain ⟨_,_,c,d,ej,fj⟩ := shape (Nat.le_of_lt hj)
  intro eq
  rw [fi,fj] at eq
  have less {a b c d : Nat} (e : 2^a*3^b = 2^c*3^d) : a ≤ c :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((by decide : Nat.Coprime 2 3).pow a d).dvd_of_dvd_mul_right
        (by rw [← e]; exact Nat.dvd_mul_right _ _))
  have ac := Nat.le_antisymm (less eq) (less eq.symm)
  rw [ac] at eq
  have bd := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  rcases Nat.lt_trichotomy b d with lt|same|gt
  · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) lt) bd
  · omega
  exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) gt) bd.symm

def Clear (u v k x : Nat) := ∀ i, i < k → Full u v (scale k i*x)

theorem Clear.base (c : Clear u v k x) (hk : 0 < k) : Full u v (3^k*x) := c 0 hk

private theorem multiply {a d : Nat} (g : Star u v) (hd : d = 2 ∨ d = 3)
    (hi : Full u v (d*a*x)) (lo : Full u v (a*x)) :
    colour u v (d*a*x)%5 = (d*colour u v (a*x))%5 := by
  rw [Nat.mul_assoc] at hi ⊢
  have e : d*(a*x)/d = a*x := Nat.mul_div_cancel_left _ (by omega)
  have t := project g hd hi (by rwa [e])
  rwa [e] at t

theorem preserve (g : Star u v) (cx : Clear u v k x) (cy : Clear u v k y)
    (diff : colour u v (3^k*x)%5 ≠ colour u v (3^k*y)%5) (hi : i < k) :
    colour u v (scale k i*x)%5 ≠ colour u v (scale k i*y)%5 := by
  induction i with
  | zero => exact diff
  | succ i ih =>
    have prior := ih (by omega)
    have fx := cx i (by omega)
    have fy := cy i (by omega)
    have gx := cx _ hi
    have gy := cy _ hi
    rcases next (show i < k by omega) with e|e
    · rw [e] at gx gy ⊢
      rw [multiply g (.inl rfl) gx fx,multiply g (.inl rfl) gy fy]
      omega
    rw [e] at fx fy prior
    rw [multiply g (.inr rfl) fx gx,multiply g (.inr rfl) fy gy] at prior
    omega

end IMark.Long.Cascade.Band
