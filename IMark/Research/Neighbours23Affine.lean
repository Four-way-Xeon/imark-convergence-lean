import IMark.Research.Neighbours23Pressure
import IMark.Research.Transfer14Coprime

/-!
# Unconditional positive density on Dn+1 when five does not divide D

The two possible peaks from the right-neighbour estimate differ by
five. Both give the same ordinary interval after reducing its radius
by one. We use a single displacement throughout each progression, so
an index of a losing position can be charged at most twice.
-/

namespace IMark.Long.Neighbours23.Pressure

open GrowthWeight OffsetGrid

variable {x D k t δ r N : Nat}

/-- Fix the same translation for both possible peak positions. -/
private theorem displacement (hd : ¬ 5 ∣ D) (big : 10*D+238 < 3^k) :
    ∃ δ t, 0 < t ∧ t ≤ D ∧ D*δ+5*t = 5*(13001*3^k-20)+4 := by
  have hD : 0 < D := by omega
  obtain ⟨s,lo,hi,m⟩ := align 4 hd
  have small : D*s ≤ D*104 := Nat.mul_le_mul_left _ hi
  let z := 13001*3^k-20
  let q := z-1-(D*s-4)/5
  have le := Nat.le_mul_of_pos_left s hD
  have e : 5*q+D*s+5 = 5*z+4 := by unfold q z; omega
  refine ⟨s+5*(q/D),q%D+1,by omega,by have := Nat.mod_lt q hD; omega,?_⟩
  have := Nat.div_add_mod q D
  rw [Nat.mul_add,Nat.mul_left_comm D 5]
  unfold z at e
  omega

/-- The smaller of the two radii works even when the weight came
from the term five positions before the centre. -/
private theorem common_zone (big : 10*D+238 < 3^k)
    (high : 39003*3^k ≤ weight 2 3 x ∨ 39003*3^k ≤ weight 2 3 (x-5)) :
    Zone 2 3 (x-5*(13001*3^k-20)) (13001*3^k-21) := by
  have g : Rank.Star 2 3 := .inr ⟨rfl,rfl⟩
  rcases high with top|before
  · have z := zone_of_weight (x := x) (r := 13001*3^k-20) g (by omega)
    exact z.sub (by omega) (by omega) rfl
  have z := zone_of_weight (x := x-5) (r := 13001*3^k-21) g (by omega)
  rwa [show x-5-5*(13001*3^k-21) = x-5*(13001*3^k-20) by omega] at z

theorem translated_hit (big : 10*D+238 < 3^k) (ht : 0 < t) (hl : t ≤ D)
    (eq : D*δ+5*t = 5*(13001*3^k-20)+4)
    (dvd : 3^k ∣ x) (large : 5*(39003*3^k)+10 ≤ x)
    (high : 39003*3^k ≤ weight 2 3 x ∨ 39003*3^k ≤ weight 2 3 (x-5)) :
    D*δ < x ∧ Z (x-D*δ+1) := by
  have zone := common_zone big high
  obtain ⟨m,hm⟩ := dvd
  let q := m-65005
  have e : 3^k*q = x-65005*3^k := by
    rw [hm,Nat.mul_comm 65005,← Nat.mul_sub]
  have h := (zone.flanks (k := k) (L := D) (.inr ⟨rfl,rfl⟩) (by omega) ht hl q
    (by omega) (by omega)).1
  rw [show x-5*(13001*3^k-20)+5*t-3 = x-D*δ+1 by omega] at h
  exact ⟨by omega,h⟩

def PairHit (D δ m : Nat) : Prop :=
  Z (D*m+1) ∨ (δ < m ∧ Z (D*(m-δ)+1))

instance : DecidablePred (PairHit D δ) := fun _ => by unfold PairHit; infer_instance

/-- One of two translated indices is reached at a bounded smooth
multiple of every input. The displacement depends on D only. -/
theorem affine_cover (hd : ¬ 5 ∣ D) :
    ∃ δ, ShiftCover.Cover (PairHit D δ) (cap (CoprimeSteps.radius D)) := by
  obtain ⟨k,big,small⟩ := next_power (by decide : 1 < 3) (by omega : 0 < 10*D+238)
  obtain ⟨δ,t,ht,hl,eq⟩ := displacement hd big
  let r := 39003*3^k
  have le : r ≤ CoprimeSteps.radius D := by unfold r CoprimeSteps.radius; omega
  have grow : cap r ≤ cap (CoprimeSteps.radius D) := by
    rw [cap_eq,cap_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
  refine ⟨δ,?_⟩
  intro n hn
  apply Classical.byContradiction
  intro no
  have miss : Miss (D*n) (cap r) := by
    intro i j bound hit
    apply no
    refine ⟨i,j,Nat.le_trans bound grow,Or.inl ?_⟩
    rw [Nat.mul_left_comm D]
    exact hit
  obtain ⟨y,⟨i,j,rfl,room⟩,dvd,large,high⟩ := miss.peak (Nat.mul_pos (by omega) hn)
    (k := k) (by unfold r; omega)
  obtain ⟨lo,z⟩ := translated_hit big ht hl eq dvd large high
  unfold GrowthSquare.place at lo z
  rw [Nat.mul_left_comm (2^i*3^j)] at lo z
  rw [← Nat.mul_sub] at z
  exact no ⟨i,j,Nat.le_trans room grow,Or.inr ⟨Nat.lt_of_mul_lt_mul_left lo,z⟩⟩

private theorem charge (D δ N : Nat) :
    ShiftCover.count (PairHit D δ) 1 N ≤
      2 * ShiftCover.count (fun y => Z (y+1)) D N := by
  let S := (List.range (N+1)).filter fun n => decide (0 < n ∧ PairHit D δ (1*n))
  let T := (List.range (N+1)).filter fun n => decide (0 < n ∧ Z (D*n+1))
  have nd : S.Nodup := List.filter_sublist.nodup List.nodup_range
  have sub : S ⊆ T ++ T.map (· + δ) := by
    intro n hn
    obtain ⟨r,t⟩ := List.mem_filter.mp hn
    obtain ⟨p,h⟩ := of_decide_eq_true t
    rw [Nat.one_mul] at h
    have le := List.mem_range.mp r
    rw [List.mem_append]
    rcases h with z|⟨lt,z⟩
    · exact .inl (List.mem_filter.mpr ⟨r,decide_eq_true ⟨p,z⟩⟩)
    exact .inr (List.mem_map.mpr ⟨n-δ,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,z⟩⟩,by omega⟩)
  have up := nd.length_le_of_subset sub
  rw [List.length_append,List.length_map] at up
  change S.length ≤ 2*T.length
  omega

/-- Indices range from one through N. This bound has no convergence
hypothesis. Its denominator is quartic in the progression step. -/
theorem coprime_density (hd : ¬ 5 ∣ D) (N : Nat) :
    N / (644972544 * (CoprimeSteps.radius D)^4) ≤
      ShiftCover.count (fun y => Z (y+1)) D N := by
  obtain ⟨δ,h⟩ := affine_cover hd
  have up := Nat.le_trans (h.count (by decide : 0 < 1) N) (charge D δ N)
  have le := Nat.div_le_div_right (c := 2) up
  rw [Nat.div_div_eq_div_mul,cap_eq,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    show ∀ a : Nat, 107495424*a*3*2 = 644972544*a by intro a; omega] at le
  exact le

end IMark.Long.Neighbours23.Pressure
