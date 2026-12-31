import IMark.Research.GrowthRoughCount
import IMark.Research.GrowthLocal

/-!
# Prefix density gaps and logarithmic subsequences

The upper limit of the losing proportion is bounded away from two
fifths exactly when the total five-window shortfall has positive
lower density. A comparison on enlarged intervals also transports
logarithmically small counts along unbounded ternary prefixes.
-/

namespace IMark.Long.GrowthRough

open GrowthCloud Density PhaseDensity
open IMark.GrowthDisk (Cheap)

variable {u v A N B C : Nat} {f g : Nat → Nat}

private theorem shifted (f : Nat → Nat) (A i N : Nat) :
    total (fun n => f (n+i)) A N = total f (A+i) N := by
  induction N generalizing A with
  | zero => rfl
  | succ N ih => rw [total,ih,total.eq_2 f,show A+1+i = A+i+1 by omega]

private theorem balance (g : Row u v) (A N : Nat) :
    total (deficit u v) A N + total (window u v) A N = 2*N := by
  induction N generalizing A with
  | zero => rfl
  | succ N ih =>
    rw [total,total.eq_2 (window u v)]
    have := ih (A+1)
    have := (window_info g A).1
    unfold deficit at *
    omega

theorem deficit_lower (g : Row u v) (A N : Nat) :
    2*N ≤ total (deficit u v) A N + 5*count u v A N + 15 := by
  have h : total (window u v) A N ≤ 5*count u v A (N+4) := by
    rw [show window u v = fun n => total (fun i => mark u v (n+i)) 0 5 by rfl]
    rw [swap (fun i n => mark u v (n+i))]
    apply upper
    intro i _ hi
    rw [shifted]
    exact within _ (by omega) (by omega)
  have endcap := count_le g (A+N) 4
  have eq := balance g A N
  unfold count at *
  rw [total_add] at h
  omega

def Gap (u v : Nat) :=
  ∃ K S : Nat, 0 < K ∧ ∀ N, S ≤ N → K*(5*count u v 0 N)+N ≤ K*(2*N)

theorem frequent_iff_gap (g : Row u v) : Frequent (deficit u v) ↔ Gap u v := by
  constructor
  · rintro ⟨K,S,hk,freq⟩
    refine ⟨2*K,S+14*K,by omega,?_⟩
    intro N hn
    have h := Nat.mul_le_mul_left K (deficit_upper g 0 N)
    rw [Nat.mul_add,Nat.mul_add] at h
    have := freq N (by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  · rintro ⟨K,S,hk,gap⟩
    refine ⟨2*K,S+30*K,by omega,?_⟩
    intro N hn
    have h := Nat.mul_le_mul_left K (deficit_lower g 0 N)
    rw [Nat.mul_add,Nat.mul_add] at h
    have := gap N (by omega)
    rw [Nat.mul_assoc]
    omega

theorem Frequent.mono (h : Frequent f) (le : ∀ n, f n ≤ g n) : Frequent g := by
  obtain ⟨K,S,hk,freq⟩ := h
  exact ⟨K,S,hk,fun N hn => Nat.le_trans (freq N hn) (Nat.mul_le_mul_left _
    (GrowthCloud.mono fun i _ _ => le i))⟩

theorem rare_cheap (h : Rare f B C) : Cheap f := by
  let b := B+1
  refine ⟨total f 0 b+C,?_⟩
  intro j
  refine ⟨j,Nat.le_refl _,?_⟩
  have high : 3^j ≤ 3^j*b := Nat.le_mul_of_pos_right _ (by unfold b; omega)
  have start : b ≤ 3^j*b := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have bound := within f (A := 0) (a := 0) (n := 3^j) (N := b+(3^j*b-b)) (by omega) (by omega)
  rw [total_add,Nat.zero_add] at bound
  have := geometric h (A := b) (by unfold b; omega) j
  rw [Nat.mul_succ,Nat.mul_comm _ j,Nat.mul_add]
  omega

theorem Comparison.cheap (h : Comparison f g C) (small : Cheap g) : Cheap f := by
  obtain ⟨K,pick⟩ := small
  refine ⟨total f 0 77760+3*C*K,?_⟩
  intro R
  obtain ⟨j,large,low⟩ := pick (R+77762)
  let k := j-2
  have lt : k < 3^k := Nat.lt_pow_self (by decide)
  have good : 77760 ≤ 3^k := by unfold k at *; omega
  have big : 3^j = 3^k * 9 := by
    conv => lhs; rw [show j = k+2 by unfold k; omega,Nat.pow_add]
  have sub : total f 77760 (3^k-77760) ≤ C*(K*(j+1)) := by
    apply Nat.le_trans (h _ _ (Nat.le_refl _))
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (within g (by omega) (by omega)) low
  refine ⟨k,by unfold k; omega,?_⟩
  have eq := total_add f 0 77760 (3^k-77760)
  rw [Nat.add_sub_of_le good,Nat.zero_add] at eq
  have times := Nat.mul_le_mul_left (C*K) (show j+1 ≤ 3*(k+1) by unfold k; omega)
  rw [Nat.mul_assoc C K] at times
  rw [Nat.add_mul,show 3*C*K*(k+1) = C*K*(3*(k+1)) by ac_rfl]
  have := Nat.le_mul_of_pos_right (total f 0 77760) (show 0 < k+1 by omega)
  omega

end IMark.Long.GrowthRough
