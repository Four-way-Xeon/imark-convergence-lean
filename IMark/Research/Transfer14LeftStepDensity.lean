import IMark.Research.Transfer14LeftStepPull

/-!
# A smaller rectangle for positive density of losing left neighbours

In the low-weight branch we read the opening directly at the recovered
zero. The two exponents chosen for the desired length suffice. In the
high-weight branch the same backward translation as before still works.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthWeight OffsetGrid
open GrowthSquare (place)
open Pressure (Reach)

variable {x k t D r δ L a b R : Nat}

def copyLimit (R L : Nat) := 2*(R*R)*(6*(L*L))

private theorem copyLimit_eq (R L : Nat) : copyLimit R L = 12*R^2*L^2 := by
  unfold copyLimit
  rw [Nat.pow_two,Nat.pow_two,show 12 = 2*6 by decide]
  ac_rfl

/-- No convergence assumption is used in either branch. -/
theorem Avoid.copy_exact_or_peak (h : Avoid x (copyLimit R L)) (hx : 0 < x)
    (hl : 0 < L) (large : 3^k ≤ R) :
    ∃ y, Reach x y (copyLimit R L) ∧
      ((Z y ∧ Same y 0 (L+1)) ∨ (3^k ∣ y ∧ R ≤ weight 2 3 y)) := by
  have hr := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) large
  obtain ⟨p,pl,pu⟩ := next_power (by decide : 1 < 2) hl
  obtain ⟨q,ql,qu⟩ := next_power (by decide : 1 < 3) hl
  obtain ⟨a,b,ha,hb,_,cap⟩ := Aligned.balanced hr
  let m := 2*(R*R)*(6*(L*L))
  have room (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
      2^(i+p)*3^(j+q) ≤ m := by
    have d : 2^i*3^j ≤ 2*(R*R) := Nat.le_trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
        (Nat.pow_le_pow_right (by decide) hj)) cap
    have e : 2^p*3^q ≤ 6*(L*L) := by
      rw [show 6*(L*L) = 2*L*(3*L) by rw [show 6 = 2*3 by decide]; ac_rfl]
      exact Nat.mul_le_mul pu qu
    rw [Nat.pow_add,Nat.pow_add,show 2^i*2^p*(3^j*3^q) = 2^i*3^j*(2^p*3^q) by ac_rfl]
    exact Nat.mul_le_mul d e
  have eq (i j : Nat) : place x p q*(2^i*3^j) = place x (i+p) (j+q) := by
    unfold place
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  have reach (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
      Reach x (place x (i+p) (j+q)) (copyLimit R L) := by
    exact ⟨_,_,rfl,room i j hi hj⟩
  by_cases top : R ≤ weight 2 3 (2^a*3^b*(place x p q))
  · rw [Nat.mul_comm (2^a*3^b),eq] at top
    refine ⟨_,reach a b (by omega) (by omega),.inr ⟨?_,top⟩⟩
    have le : k ≤ b := by
      by_cases e : k ≤ b
      · exact e
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
      omega
    rw [← eq]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ le) _) _
  obtain ⟨i,j,hi,hj,z⟩ := Aligned.box_multiple (x := place x p q) (r := R-1)
    (a := a) (b := b) (u := 2) (v := 3) (by omega) (by omega) (by omega)
  rw [eq] at z
  have anchor := reach i j hi hj
  have pos := GrowthSquare.pos hx (i+p) (j+q)
  have aligned : 6 ∣ place x (i+p) (j+q) := by
    have hp : 1 ≤ p := by
      by_cases e : p = 0
      · subst p
        simp at pl
        omega
      omega
    have hq : 1 ≤ q := by
      by_cases e : q = 0
      · subst q
        simp at ql
        omega
      omega
    exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul
      (Nat.pow_dvd_pow 2 (by omega : 1 ≤ i+p)) (Nat.pow_dvd_pow 3 (by omega : 1 ≤ j+q))) _
  have right : Z (place x (i+p) (j+q)+1) := by
    apply Classical.byContradiction
    intro off
    have pair := GrowthLadder23.Quiet.left (Nat.le_of_dvd pos aligned) aligned ⟨h _ anchor,off⟩
    exact Tracks.sub_u_ne (by decide) (by omega) z pair.2
  refine ⟨_,anchor,.inl ⟨z,?_⟩⟩
  intro t ht le
  rw [Nat.zero_add]
  exact h.read_exact hx (room i j hi hj) right ht
    (Nat.lt_of_lt_of_le (by omega : t < 2^p) (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.lt_of_lt_of_le (by omega : t < 3^q) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem early_three_cover (hd : ¬ 5 ∣ D) (pos : 1 < D*r) (seed : Z (D*r-1)) :
    ∃ δ, ShiftCover.Cover (Three D r δ) (copyLimit (CoprimeSteps.radius D) (D*r-1)) := by
  obtain ⟨k,big,small⟩ := next_power (by decide : 1 < 3) (by omega : 0 < 10*D+238)
  obtain ⟨δ,t,ht,hl,eq⟩ := displacement hd big
  let R := 39003*3^k
  have le : R ≤ CoprimeSteps.radius D := by unfold R CoprimeSteps.radius; omega
  have grow : copyLimit R (D*r-1) ≤ copyLimit (CoprimeSteps.radius D) (D*r-1) := by
    rw [copyLimit_eq,copyLimit_eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
  refine ⟨δ,?_⟩
  intro n hn
  apply Classical.byContradiction
  intro no
  have miss : Avoid (D*n) (copyLimit R (D*r-1)) := by
    rintro _ ⟨i,j,rfl,bound⟩ hit
    apply no
    refine ⟨i,j,Nat.le_trans bound grow,.inl (.inl ?_)⟩
    rw [Nat.mul_left_comm D]
    exact hit
  obtain ⟨y,⟨i,j,rfl,room⟩,out⟩ := miss.copy_exact_or_peak (Nat.mul_pos (by omega) hn)
    (by omega) (k := k) (by unfold R; omega)
  refine no ⟨i,j,Nat.le_trans room grow,?_⟩
  rcases out with ⟨_,same⟩|⟨dvd,high⟩
  · have z := (same (D*r-1) (by omega) (by omega)).mpr (by simpa using seed)
    rw [GrowthSquare.place,Nat.mul_left_comm (2^i*3^j)] at z
    refine .inl (.inr ?_)
    rw [Nat.mul_add,Nat.add_sub_assoc (by omega : 1 ≤ D*r)]
    exact z
  obtain ⟨lo,z⟩ := earlier big ht hl eq dvd high
  unfold GrowthSquare.place at lo z
  rw [Nat.mul_left_comm (2^i*3^j)] at lo z
  rw [← Nat.mul_sub] at z
  exact .inr ⟨Nat.lt_of_mul_lt_mul_left lo,z⟩

private theorem early_charge (D r δ N : Nat) (k : Nat) (extra : δ ≠ 0 → 0 < k) :
    ShiftCover.count (Three D r δ) 1 (N-r) ≤
      (2+k) * ShiftCover.count (fun y => Z (y-1)) D N := by
  let S := (List.range (N-r+1)).filter fun n => decide (0 < n ∧ Three D r δ (1*n))
  let T := (List.range (N+1)).filter fun n => decide (0 < n ∧ Z (D*n-1))
  have nd : S.Nodup := List.filter_sublist.nodup List.nodup_range
  have sub : S ⊆ T ++ T.map (· - r) ++ (if δ = 0 then [] else T.map (· + δ)) := by
    intro n hn
    obtain ⟨b,t⟩ := List.mem_filter.mp hn
    obtain ⟨p,h⟩ := of_decide_eq_true t
    rw [Nat.one_mul] at h
    have le := List.mem_range.mp b
    rw [List.mem_append,List.mem_append]
    rcases h with (z|z)|⟨lt,z⟩
    · exact .inl (.inl (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨p,z⟩⟩))
    · exact .inl (.inr (List.mem_map.mpr ⟨n+r,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,z⟩⟩,by omega⟩))
    by_cases e : δ = 0
    · rw [e,Nat.sub_zero] at z
      exact .inl (.inl (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨p,z⟩⟩))
    simp only [e,↓reduceIte]
    exact .inr (List.mem_map.mpr ⟨n-δ,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,z⟩⟩,by omega⟩)
  have up := nd.length_le_of_subset sub
  rw [List.length_append,List.length_append,List.length_map] at up
  change S.length ≤ (2+k)*T.length
  rw [Nat.add_mul]
  split at up
  · simp only [List.length_nil] at up
    omega
  next e =>
    rw [List.length_map] at up
    have := Nat.le_mul_of_pos_left T.length (extra e)
    omega

/-- The copy has no factor-144 margin, improving the denominator
from 15552 to 108 while keeping the same hypotheses and witness. -/
theorem early_left_density (hd : ¬ 5 ∣ D) (pos : 1 < D*r) (seed : Z (D*r-1)) (N : Nat) :
    (N-r) / (108 * (CoprimeSteps.radius D)^2 * (D*r-1)^2) ≤
      ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨δ,h⟩ := early_three_cover hd pos seed
  have up := Nat.le_trans (h.count (by decide : 0 < 1) (N-r)) (early_charge D r δ N 1 (by omega))
  have le := Nat.div_le_div_right (c := 3) up
  have eq (a b : Nat) : 12*a*b*3*3 = 108*a*b := by
    rw [show 108 = 12*3*3 by decide]
    ac_rfl
  rw [Nat.div_div_eq_div_mul,copyLimit_eq,Nat.mul_div_cancel_left _ (by decide : 0 < 3),eq] at le
  exact le

/-- Bounded projection weights alone suffice for every step D, including
those divisible by five. Only two translated sets are needed. -/
theorem limited_left_density (low : ∀ y, weight 2 3 y < R)
    (pos : 1 < D*r) (seed : Z (D*r-1)) (N : Nat) :
    (N-r) / (72 * R^2 * (D*r-1)^2) ≤ ShiftCover.count (fun y => Z (y-1)) D N := by
  have cover : ShiftCover.Cover (Three D r 0) (copyLimit R (D*r-1)) := by
    intro n hn
    apply Classical.byContradiction
    intro none
    have miss : Avoid (D*n) (copyLimit R (D*r-1)) := by
      rintro _ ⟨i,j,rfl,le⟩ z
      refine none ⟨i,j,le,.inl (.inl ?_)⟩
      rw [Nat.mul_left_comm D]
      exact z
    have positive : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) (low 0)
    obtain ⟨y,reach,out⟩ := miss.copy_exact_or_peak
      (Nat.mul_pos (Nat.pos_of_mul_pos_right (by omega : 0 < D*r)) hn)
      (by omega) (k := 0) positive
    obtain ⟨_,same⟩ := out.resolve_right (fun p => Nat.not_le_of_lt (low _) p.2)
    obtain ⟨i,j,rfl,room⟩ := reach
    have z := (same (D*r-1) (by omega) (by omega)).mpr (by simpa using seed)
    rw [place,Nat.mul_left_comm (2^i*3^j)] at z
    refine none ⟨i,j,room,.inl (.inr ?_)⟩
    rw [Nat.mul_add,Nat.add_sub_assoc (by omega : 1 ≤ D*r)]
    exact z
  have up := Nat.le_trans (cover.count (by decide : 0 < 1) (N-r))
    (early_charge D r 0 N 0 (by omega))
  have le := Nat.div_le_div_right (c := 2) up
  have eq (a b : Nat) : 12*a*b*3*2 = 72*a*b := by
    rw [show 72 = 12*3*2 by decide]
    ac_rfl
  rw [Nat.div_div_eq_div_mul,copyLimit_eq,Nat.mul_div_cancel_left _ (by decide : 0 < 2),eq] at le
  exact le

/-- A positive lower bound on every prefix, in integer form. -/
def FrequentLeft (D : Nat) := ∃ C, 0 < C ∧ ∀ N,
  N/C ≤ ShiftCover.count (fun y => Z (y-1)) D N

private theorem frequent_of_bound {M : Nat} (hm : 0 < M)
    (count : ∀ N, (N-r)/M ≤ ShiftCover.count (fun y => Z (y-1)) D N) :
    FrequentLeft D := by
  refine ⟨M+r,by omega,fun N => Nat.le_trans ?_ (count N)⟩
  by_cases zero : N/(M+r) = 0
  · rw [zero]
    exact Nat.zero_le _
  have le := Nat.div_mul_le_self N (M+r)
  have enough := Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero zero)
  rw [Nat.mul_add] at le
  exact (Nat.le_div_iff_mul_le hm).mpr (by omega)

/-- A sparse left progression must be empty if either the step is
prime to five or the weights are bounded. -/
theorem frequent_iff (hd : 0 < D) (ok : ¬ 5 ∣ D ∨ ¬ Unbounded 2 3) :
    FrequentLeft D ↔ ¬ NoLeft D := by
  constructor
  · rintro ⟨C,hC,count⟩ empty
    have le := count C
    rw [Nat.div_self hC] at le
    unfold ShiftCover.count at le
    obtain ⟨n,hn⟩ := List.length_pos_iff_exists_mem.mp le
    have pair := of_decide_eq_true (List.mem_filter.mp hn).2
    exact empty n pair.1 pair.2
  intro notEmpty
  have exists_seed : ∃ r, 1 < D*r ∧ Z (D*r-1) := by
    by_cases small : D = 1
    · subst D
      exact ⟨2,by decide,by decide +kernel⟩
    apply Classical.byContradiction
    intro none
    exact notEmpty fun n hn z => none ⟨n,Nat.lt_of_lt_of_le (by omega : 1 < D)
      (Nat.le_mul_of_pos_right D hn),z⟩
  obtain ⟨r,pos,z⟩ := exists_seed
  rcases ok with prime|limited
  · exact frequent_of_bound (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.pow_pos (by unfold CoprimeSteps.radius; omega))) (Nat.pow_pos (by omega)))
      (early_left_density prime pos z)
  unfold Unbounded at limited
  obtain ⟨B,small⟩ := Classical.not_forall.mp limited
  have low (y : Nat) : weight 2 3 y < B+1 :=
    Nat.lt_succ_of_le (Nat.le_of_not_gt (fun le => small ⟨y,le⟩))
  exact frequent_of_bound (Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (by omega)))
    (limited_left_density low pos z)

/-- In the residual case every positive step has positive lower
density of losing left neighbours in ordinary prefixes. -/
theorem frequent_of_failure (fail : ¬ ∃ c, PaperBound 2 3 c)
    (limited : ¬ Unbounded 2 3) (hd : 0 < D) : FrequentLeft D :=
  (frequent_iff hd (.inr limited)).mpr fun empty => fail ⟨_,empty.early_linear hd limited⟩

theorem sparse_dichotomy (hd : 0 < D) (sparse : ¬ FrequentLeft D) :
    (5 ∣ D ∧ Unbounded 2 3) ∨ PaperBound 2 3 (2*earlySpan D+689) := by
  by_cases high : 5 ∣ D ∧ Unbounded 2 3
  · exact .inl high
  have ok : ¬ 5 ∣ D ∨ ¬ Unbounded 2 3 := by
    by_cases five : 5 ∣ D
    · exact .inr fun u => high ⟨five,u⟩
    exact .inl five
  have empty := Classical.byContradiction fun n => sparse ((frequent_iff hd ok).mpr n)
  exact empty.early_dichotomy hd

end IMark.Long.Neighbours23.Reverse
