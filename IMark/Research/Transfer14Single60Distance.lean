import IMark.Research.Transfer14Single60Model

/-!
# Distances from a single losing centre to the step-sixty sample

A row with origin Cb represents the original centre 5n = Cb+t.
A sample row with origin cb has dilation d satisfying dc = 12C.
The two lemmas below control the effect of finite column offsets.
-/

namespace IMark.Long.Train.Single60

open Rank

variable {u v b n d c C i t K L D : Nat}

def Located (u v n : Nat) : Prop :=
  ∃ d j, 2 ≤ d ∧ d ≤ 1944 ∧ n ≤ d*j+2203 ∧ d*j ≤ n+805 ∧ Hit u v j

theorem column_bound (scale : d ≤ K*D) (limit : i < L/D+24) (size : K*L ≤ 48300) :
    d*i ≤ 48300+23*d := by
  have hi := Nat.mul_le_mul_left d (by omega : i ≤ L/D+23)
  have left := Nat.mul_le_mul_right (L/D) scale
  rw [Nat.mul_assoc] at left
  have cap := Nat.mul_le_mul_left K (Nat.mul_div_le L D)
  rw [Nat.mul_add,Nat.mul_comm d 23] at hi
  omega

theorem locate_sample (g : Star u v) (eq : 5*n = C*b+t) (ht : t < 3240)
    (dv : 12 ∣ c) (match_scale : d*c = 12*C) (dl : 2 ≤ d) (du : d ≤ 1944)
    (hi : d*i ≤ 48300+23*d) (res : (c*(b%5)+i)%60 = 24*u)
    (z : value u v (c*b+i) ≠ 0) : Located u v n := by
  have rem : (c*b+i)%60 = 24*u := by
    obtain ⟨k,e⟩ := dv
    have e' : c*b+i = c*(b%5)+i+60*(k*(b/5)) := by
      have s := congrArg (c*·) (Nat.div_add_mod b 5)
      rw [Nat.mul_add,← Nat.mul_assoc] at s
      have ck : c*5 = 60*k := by omega
      rw [ck,Nat.mul_assoc] at s
      omega
    rwa [e',Nat.add_mul_mod_self_left]
  let j := (c*b+i)/60
  have pos : 60*j+24*u = c*b+i := by
    have h := Nat.div_add_mod (c*b+i) 60
    rw [rem] at h
    exact h
  have hit : Hit u v j := by unfold Hit; rwa [pos]
  have top := congrArg (12*·) eq
  have low := congrArg (d*·) pos
  change 12*(5*n) = 12*(C*b+t) at top
  change d*(60*j+24*u) = d*(c*b+i) at low
  rw [Nat.mul_add] at top
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm d 60,← Nat.mul_assoc d c,
    match_scale,Nat.mul_assoc 12 C b] at low
  have ug := g
  unfold Star at ug
  have lower := Nat.mul_le_mul_left d (by omega : 24 ≤ 24*u)
  have upper := Nat.mul_le_mul_left d (by omega : 24*u ≤ 48)
  rw [Nat.mul_comm d 24] at lower
  rw [Nat.mul_comm d 48] at upper
  exact ⟨d,j,dl,du,by omega,by omega,hit⟩

end IMark.Long.Train.Single60
