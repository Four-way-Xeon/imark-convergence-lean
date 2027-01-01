import IMark.Research.Neighbours23Reverse
import IMark.Research.Transfer14Coprime

/-!
# One left occurrence implies positive density for steps prime to five

Start with any losing positive heap Dr-1. In a rectangle avoiding
left hits there are two alternatives. A heavy corner gives a fixed
backward translation by a modular calculation. A light corner gives
a losing centre and hence a copy containing the original occurrence.
At most three translations are needed, independently of the input.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthWeight OffsetGrid
open GrowthSquare (place)
open Pressure (Reach)

variable {x k t D r δ L a b R : Nat}

theorem displacement (hd : ¬ 5 ∣ D) (big : 10*D+238 < 3^k) :
    ∃ δ t, 0 < t ∧ t ≤ D ∧ D*δ+5*t = 5*(13001*3^k-20)+2 := by
  have hD : 0 < D := by omega
  obtain ⟨s,lo,hi,m⟩ := align 2 hd
  have small : D*s ≤ D*104 := Nat.mul_le_mul_left _ hi
  let z := 13001*3^k-20
  let q := z-1-(D*s-2)/5
  have le := Nat.le_mul_of_pos_left s hD
  have e : 5*q+D*s+5 = 5*z+2 := by unfold q z; omega
  refine ⟨s+5*(q/D),q%D+1,by omega,by have := Nat.mod_lt q hD; omega,?_⟩
  have := Nat.div_add_mod q D
  rw [Nat.mul_add,Nat.mul_left_comm D 5]
  unfold z at e
  omega

/-- The heavy branch gives a left hit at a fixed negative shift. -/
theorem earlier (big : 10*D+238 < 3^k) (ht : 0 < t) (hl : t ≤ D)
    (eq : D*δ+5*t = 5*(13001*3^k-20)+2)
    (dvd : 3^k ∣ x) (high : 39003*3^k ≤ weight 2 3 x) :
    D*δ < x ∧ Z (x-D*δ-1) := by
  let z := 13001*3^k-20
  have zone := zone_of_weight (x := x) (r := z) (.inr ⟨rfl,rfl⟩ : Rank.Star 2 3) (by unfold z; omega)
  have room := zone.left
  have gap : D*δ+5*t = 5*z+2 := eq
  have width : 5*z = 65005*3^k-100 := by unfold z; omega
  obtain ⟨m,hm⟩ := dvd
  let q := m-65005
  have e : 3^k*q = x-65005*3^k := by
    rw [hm,Nat.mul_comm 65005,← Nat.mul_sub]
  have h := (zone.flanks (k := k) (L := D) (.inr ⟨rfl,rfl⟩)
    (by unfold z; omega) ht hl q (by omega) (by omega)).1
  rw [show x-5*z+5*t-3 = x-D*δ-1 by omega] at h
  exact ⟨by omega,h⟩

def orbitLimit (R L : Nat) := 2*(R*R)*(6*(L*L))*144

private theorem orbitLimit_eq (R L : Nat) : orbitLimit R L = 1728*R^2*L^2 := by
  unfold orbitLimit
  rw [Nat.pow_two,Nat.pow_two,show 1728 = 2*6*144 by decide]
  ac_rfl

/-- No convergence assumption is used in either branch. -/
theorem Avoid.copy_or_peak (h : Avoid x (orbitLimit R L)) (hx : 0 < x)
    (hl : 0 < L) (large : 3^k ≤ R) :
    ∃ y, Reach x y (orbitLimit R L) ∧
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
  have eq (i j : Nat) : 144*place x p q*(2^i*3^j) = 144*place x (i+p) (j+q) := by
    unfold place
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  have reach (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
      Reach x (144*place x (i+p) (j+q)) (orbitLimit R L) := by
    have step : Reach x (place x (i+p) (j+q)) m := ⟨_,_,rfl,room i j hi hj⟩
    exact step.trans ⟨4,2,rfl,by decide⟩
  by_cases top : R ≤ weight 2 3 (2^a*3^b*(144*place x p q))
  · rw [Nat.mul_comm (2^a*3^b),eq] at top
    refine ⟨_,reach a b (by omega) (by omega),.inr ⟨?_,top⟩⟩
    have le : k ≤ b := by
      by_cases e : k ≤ b
      · exact e
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
      omega
    rw [← eq]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ le) _) _
  obtain ⟨i,j,hi,hj,z⟩ := Aligned.box_multiple (x := 144*place x p q) (r := R-1)
    (a := a) (b := b) (u := 2) (v := 3) (by omega) (by omega) (by omega)
  rw [eq] at z
  have anchor := reach i j hi hj
  have pos := GrowthSquare.pos hx (i+p) (j+q)
  have right : Z (144*place x (i+p) (j+q)+1) := by
    apply Classical.byContradiction
    intro off
    have pair := GrowthLadder23.Quiet.left (by omega) (by omega) ⟨h _ anchor,off⟩
    exact Tracks.sub_u_ne (by decide) (by omega) z pair.2
  refine ⟨_,anchor,.inl ⟨z,?_⟩⟩
  intro t ht le
  rw [Nat.zero_add]
  exact h.read hx (room i j hi hj) right ht
    (Nat.lt_of_lt_of_le (by omega : t < 2^p) (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.lt_of_lt_of_le (by omega : t < 3^q) (Nat.pow_le_pow_right (by decide) (by omega)))

def Three (D r δ n : Nat) := LeftPair D r n ∨ (δ < n ∧ Z (D*(n-δ)-1))

instance : DecidablePred (Three D r δ) := fun _ => by unfold Three; infer_instance

theorem three_cover (hd : ¬ 5 ∣ D) (pos : 1 < D*r) (seed : Z (D*r-1)) :
    ∃ δ, ShiftCover.Cover (Three D r δ) (orbitLimit (CoprimeSteps.radius D) (D*r-1)) := by
  obtain ⟨k,big,small⟩ := next_power (by decide : 1 < 3) (by omega : 0 < 10*D+238)
  obtain ⟨δ,t,ht,hl,eq⟩ := displacement hd big
  let R := 39003*3^k
  have le : R ≤ CoprimeSteps.radius D := by unfold R CoprimeSteps.radius; omega
  have grow : orbitLimit R (D*r-1) ≤ orbitLimit (CoprimeSteps.radius D) (D*r-1) := by
    rw [orbitLimit_eq,orbitLimit_eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
  refine ⟨δ,?_⟩
  intro n hn
  apply Classical.byContradiction
  intro no
  have miss : Avoid (D*n) (orbitLimit R (D*r-1)) := by
    rintro _ ⟨i,j,rfl,bound⟩ hit
    apply no
    refine ⟨i,j,Nat.le_trans bound grow,.inl (.inl ?_)⟩
    rw [Nat.mul_left_comm D]
    exact hit
  obtain ⟨y,⟨i,j,rfl,room⟩,out⟩ := miss.copy_or_peak (Nat.mul_pos (by omega) hn)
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

private theorem charge_three (D r δ N : Nat) :
    ShiftCover.count (Three D r δ) 1 (N-r) ≤
      3 * ShiftCover.count (fun y => Z (y-1)) D N := by
  let S := (List.range (N-r+1)).filter fun n => decide (0 < n ∧ Three D r δ (1*n))
  let T := (List.range (N+1)).filter fun n => decide (0 < n ∧ Z (D*n-1))
  have nd : S.Nodup := List.filter_sublist.nodup List.nodup_range
  have sub : S ⊆ T ++ T.map (· - r) ++ T.map (· + δ) := by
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
    exact .inr (List.mem_map.mpr ⟨n-δ,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,z⟩⟩,by omega⟩)
  have up := nd.length_le_of_subset sub
  rw [List.length_append,List.length_map,List.length_append,List.length_map] at up
  change S.length ≤ 3*T.length
  omega

/-- On a step not divisible by five, one positive losing occurrence
forces a positive proportion on every sufficiently long prefix. -/
theorem left_coprime_density (hd : ¬ 5 ∣ D) (pos : 1 < D*r) (seed : Z (D*r-1)) (N : Nat) :
    (N-r) / (15552 * (CoprimeSteps.radius D)^2 * (D*r-1)^2) ≤
      ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨δ,h⟩ := three_cover hd pos seed
  have up := Nat.le_trans (h.count (by decide : 0 < 1) (N-r)) (charge_three D r δ N)
  have le := Nat.div_le_div_right (c := 3) up
  have eq (a b : Nat) : 1728*a*b*3*3 = 15552*a*b := by
    rw [show 15552 = 1728*3*3 by decide]
    ac_rfl
  rw [Nat.div_div_eq_div_mul,orbitLimit_eq,Nat.mul_div_cancel_left _ (by decide : 0 < 3),eq] at le
  exact le

end IMark.Long.Neighbours23.Reverse
