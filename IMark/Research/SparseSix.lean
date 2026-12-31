import IMark.Research.SparseSixModel
import IMark.Research.Transfer14FrontTripleModel
import IMark.Research.RankCuts
import IMark.Research.SparseSixBook14
import IMark.Research.SparseSixBook23

/-!
# A multiple of 30 from any sufficiently late triple

A single hit in the first game forces a zero at a multiple of 30
within nine blocks of a quotient by a scale at most 432. The second
game has one other possibility: inheritance from the rounded up
third. Every three consecutive indices include a multiple of three,
where that alternative is impossible.
-/

namespace IMark.Long.Train

open Rank SixTest

variable {u v n : Nat}

theorem SixShort.near (h : SixShort u v n) : SixNear u v n := by
  obtain ⟨r,m,hr,_,hl,hu,hd,hz⟩ := h
  exact ⟨r,m,hr,by omega,by omega,hd,hz⟩

theorem six_short14 (hn : 15552 ≤ n) (hp : value 1 4 (5*n) = 0) : SixShort 1 4 n := by
  apply Classical.byContradiction
  intro h
  let x : Witness := ⟨1,4,n,by decide,by decide,by decide,hn,hp,h,by omega⟩
  exact SixTest.Game14.impossible x.models

theorem six_short_or_third (g : Star u v) (hn : 15552 ≤ n) (hp : value u v (5*n) = 0) :
    SixShort u v n ∨ (n%3 ≠ 0 ∧ value u v (5*((n+2)/3)) = 0) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (six_short14 hn hp)
  by_cases h : SixShort 2 3 n
  · exact .inl h
  apply Or.inr
  apply Classical.byContradiction
  intro no
  have bad : n%3 = 0 ∨ value 2 3 (5*(n/3+1)) ≠ 0 := by
    by_cases hz : n%3 = 0
    · exact .inl hz
    exact .inr (fun he => no ⟨hz,by rwa [show (n+2)/3 = n/3+1 by omega]⟩)
  let x : Witness := ⟨2,3,n,by decide,by decide,by decide,hn,hp,h,fun _ => bad⟩
  exact SixTest.Game23.impossible x.models

theorem six14 (hn : 15552 ≤ n) (hp : value 1 4 (5*n) = 0) : SixNear 1 4 n :=
  (six_short14 hn hp).near

theorem six_or_third (g : Star u v) (hn : 15552 ≤ n) (hp : value u v (5*n) = 0) :
    SixNear u v n ∨ (n%3 ≠ 0 ∧ value u v (5*((n+2)/3)) = 0) :=
  (six_short_or_third g hn hp).imp_left SixShort.near

theorem six_of_multiple (g : Star u v) (hn : 15552 ≤ n) (hp : value u v (5*n) = 0)
    (hd : 3 ∣ n) : SixShort u v n :=
  (six_short_or_third g hn hp).resolve_right fun h => h.1 (Nat.mod_eq_zero_of_dvd hd)

private theorem third_hit (hp : Triple u v n) :
    ∃ j, n ≤ j ∧ j ≤ n+2 ∧ 3 ∣ j ∧ value u v (5*j) = 0 := by
  have h : 3 ∣ n ∨ 3 ∣ n+1 ∨ 3 ∣ n+2 := by omega
  rcases h with h|h|h
  · exact ⟨n,by omega,by omega,h,hp.1.1⟩
  · exact ⟨n+1,by omega,by omega,h,hp.1.2⟩
  · exact ⟨n+2,by omega,by omega,h,hp.2⟩

/-- Both floor and integer forms of the projection, with the same witness. -/
theorem six_projection (g : Star u v) (hn : 15552 ≤ n) (hp : Triple u v n) :
    ∃ r m, r < 25 ∧ scale r ≤ 432 ∧
      n/scale r ≤ m+9 ∧ m ≤ n/scale r+11 ∧
      scale r*m ≤ n+3890 ∧ n < scale r*m+4320 ∧
      6 ∣ m ∧ value u v (5*m) = 0 := by
  obtain ⟨j,hj,ht,hd,hz⟩ := third_hit hp
  obtain ⟨r,m,hr,hs,hl,hu,hm,he⟩ := six_of_multiple g (by omega) hz hd
  have pos : 0 < scale r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hq : n/scale r ≤ j/scale r := Nat.div_le_div_right hj
  have gt : n < (n/scale r+1)*scale r :=
    (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have jt : j/scale r < n/scale r+3 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.add_mul,Nat.one_mul] at gt
    rw [Nat.add_mul]
    omega
  refine ⟨r,m,hr,hs,by omega,by omega,?_,?_,hm,he⟩
  · have hx := Nat.mul_le_mul_left (scale r) hu
    rw [Nat.mul_add,Nat.mul_comm (scale r) (j/scale r)] at hx
    have hq' := Nat.div_mul_le_self j (scale r)
    omega
  · have hx := (Nat.div_lt_iff_lt_mul pos).mp (show j/scale r < m+10 by omega)
    rw [Nat.add_mul,Nat.mul_comm m (scale r)] at hx
    omega

theorem six_of_triple (g : Star u v) (hn : 15552 ≤ n) (hp : Triple u v n) :
    SixNear u v n := by
  obtain ⟨r,m,hr,_,hl,hu,_,_,hd,hz⟩ := six_projection g hn hp
  exact ⟨r,m,hr,by omega,by omega,hd,hz⟩

end IMark.Long.Train
