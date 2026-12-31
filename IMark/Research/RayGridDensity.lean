import IMark.Research.RayGrid
import IMark.Research.RayGrowth

/-!
# A fixed modulus and arbitrary subprogressions

Under a uniform bound the slow gains of the modulus-nine test have
positive lower density, even when one accepts only the five offsets
−4, −3, −2, −1, 3 from multiples of 36w, for any fixed positive w.
Different parameters congruent to 1 or 5 modulo 6 have disjoint sets
of witnesses: equality of nearby heaps forces equality of the smooth
multiples, and then of their parts coprime to six.
-/

namespace IMark.Long.RayGrid

open Density RayBalance

variable {k c i j n m w a b d : Nat}

/-- Indicator of qualifying slow gains in the five residue classes. -/
def selected (w n : Nat) : Nat :=
  if n % (36*w) = 3 ∨ 36*w ≤ n%(36*w)+4 then RayGrowth.test 9 n else 0

private theorem chosen {t : Nat} (hw : 0 < w) (h : WitnessAt k (w*t) n) :
    selected w n = 1 := by
  obtain ⟨d,⟨r,rfl⟩,_,hl,hu,hr,hf,hs⟩ := h
  have hm : 36*r*(w*t) = 36*w*(r*t) := by ac_rfl
  rw [hm] at hl hu
  have h₉ : 9 ∣ 36*w*(r*t) := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
    (by decide : 9 ∣ 36) _) _
  have h₀ : n%(36*w) = 3 ∨ 36*w ≤ n%(36*w)+4 := by
    by_cases he : 36*w*(r*t) ≤ n
    · left
      have hn : n = 3+36*w*(r*t) := by omega
      rw [hn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    right
    have hs' : n/(36*w) < r*t :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 36*w)).mpr (by rw [Nat.mul_comm (r*t)]; omega)
    have ha := Nat.mul_le_mul_left (36*w) hs'
    change 36*w*(n/(36*w)+1) ≤ _ at ha
    rw [Nat.mul_succ] at ha
    have := Nat.mod_add_div n (36*w)
    omega
  rw [selected,ite_eq_left h₀,RayGrowth.test,ite_eq_left ⟨hr,hf,hs⟩]

private theorem same_multiple (hd : 36 ∣ a) (he : 36 ∣ b)
    (ha : a ≤ n+4) (ha' : n ≤ a+3) (hb : b ≤ n+4) (hb' : n ≤ b+3) : a = b := by
  omega

theorem disjoint (hw : 0 < w) (hi : Nat.Coprime i 6) (hj : Nat.Coprime j 6)
    (ha : WitnessAt k (w*i) n) (hb : WitnessAt k (w*j) n) : i = j := by
  obtain ⟨a,da,ea,la,ua,_⟩ := ha
  obtain ⟨b,db,eb,lb,ub,_⟩ := hb
  have hm := same_multiple (Nat.dvd_mul_right_of_dvd da _)
    (Nat.dvd_mul_right_of_dvd db _) la ua lb ub
  have eq : a*i = b*j := Nat.eq_of_mul_eq_mul_left hw (by
    rw [Nat.mul_left_comm w a, Nat.mul_left_comm w b]; exact hm)
  have hc := Nat.Coprime.coprime_dvd_right eb (hi.pow_right (4*k+7))
  have hc' := Nat.Coprime.coprime_dvd_right ea (hj.pow_right (4*k+7))
  exact Nat.dvd_antisymm (hc.dvd_of_dvd_mul_left ⟨a,by rw [Nat.mul_comm i]; exact eq.symm⟩)
    (hc'.dvd_of_dvd_mul_left ⟨b,by rw [Nat.mul_comm j]; exact eq⟩)

private def unit (i : Nat) := 3*i+1+i%2

private theorem unit_coprime (i : Nat) : Nat.Coprime (unit i) 6 := by
  have h : unit i%6 = 1 ∨ unit i%6 = 5 := by unfold unit;omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec]
  rcases h with h|h <;> rw [h] <;> decide

private theorem filter_le (f : Nat → Nat) (N : Nat) :
    ((List.range N).filter fun n => f n == 1).length ≤ total f 0 N := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [List.range_succ,List.filter_append,List.length_append,total_add f 0 N 1]
    by_cases he : f N = 1
    · simpa [he,total] using ih
    simp [he,total]
    omega

/-- At least 2L different witnesses below 6w·6^(4k+7)·L. The integer
w may be chosen freely and does not affect the quotient-grid depth. -/
theorem density (hc : PaperBound 2 3 c) (hk : c+35 < 4^k) (hw : 0 < w) (L : Nat) :
    2*L ≤ total (selected w) 0 (6*w*6^(4*k+7)*L) := by
  have supply (i : Nat) : ∃ n, WitnessAt k (w*unit i) n :=
    cover hc hk (Nat.mul_pos hw (by unfold unit; omega))
  let f (i) := Classical.choose (supply i)
  have hf (i) : WitnessAt k (w*unit i) (f i) := Classical.choose_spec (supply i)
  have nd : ((List.range (2*L)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp (R := (· ≠ ·))
    · intro i j hn eq
      have he := disjoint hw (unit_coprime i) (unit_coprime j) (hf i)
        (by rw [eq]; exact hf j)
      unfold unit at he
      omega
    exact List.nodup_range
  have size : ((List.range (2*L)).map f).length = 2*L := by simp
  apply Nat.le_trans _ (filter_le _ _)
  conv => lhs;rw [← size]
  apply List.Nodup.length_le_of_subset nd
  intro n hn
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  have hl := List.mem_range.mp hi
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr ?_,beq_iff_eq.mpr (chosen hw (hf i))⟩
  obtain ⟨d,_,hd,_,hu,_⟩ := hf i
  have hp : 36 ≤ 6^(4*k+7) := Nat.pow_le_pow_right (by decide : 0 < 6)
    (by omega : 2 ≤ 4*k+7)
  have h₁ := Nat.mul_le_mul_right (w*unit i) (Nat.le_of_dvd (by omega) hd)
  have h₂ := Nat.mul_le_mul_left (6^(4*k+7)*w) (show unit i + 1 ≤ 6*L by unfold unit;omega)
  have h₃ := Nat.le_mul_of_pos_right (6^(4*k+7)) hw
  rw [Nat.mul_succ, show 6^(4*k+7)*w*(6*L) = 6*w*6^(4*k+7)*L by ac_rfl,
    Nat.mul_assoc (6^(4*k+7)) w] at h₂
  omega

theorem lower_density (hc : PaperBound 2 3 c) (hk : c+35 < 4^k) (hw : 0 < w) (N : Nat) :
    2*(N/(6*w*6^(4*k+7))) ≤ total (selected w) 0 N := by
  let D := 6*w*6^(4*k+7)
  have he := total_add (selected w) 0 (D*(N/D)) (N-D*(N/D))
  rw [Nat.add_sub_of_le (Nat.mul_div_le _ _)] at he
  rw [he]
  exact Nat.le_trans (density hc hk hw _) (Nat.le_add_right _ _)

/-- Insufficient counts for every proposed grid depth would preclude
a uniform bound. The selected modulus may vary with the depth. -/
theorem no_uniform_of_sparse (h : ∀ k, ∃ w N, 0 < w ∧
    total (selected w) 0 N < 2*(N/(6*w*6^(4*k+7)))) :
    ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  obtain ⟨w,N,hw,he⟩ := h (c+35)
  exact Nat.not_lt_of_ge (lower_density hc (k := c+35) (Nat.lt_pow_self (by decide)) hw N) he

end IMark.Long.RayGrid
