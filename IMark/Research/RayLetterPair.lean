import IMark.Research.RayLetterSharp

/-!
# A uniform game with a sharp power law for all its numerical values

For S={1,2}, D={2,3}, the game formula differs from periodically
coded valuation parity only below 13 and at 3·2^i·3^j times 5 or 11.
The resulting O(log² X) exceptions do not change the exponent.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthParity Complexity WeightBase
open IMark.Pair (bit double triple)

variable {b c m j : Nat}

private theorem exceptional (pos : 0 < m) (bad : bit m ≠ odd m) :
    ∃ i j z : Nat, m=2^i*3^j*z ∧ (z=5 ∨ z=11) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases two : 2 ∣ m
    · obtain ⟨i,j,z,e,u⟩ := ih (m/2) (by omega) (by omega) (by
        intro h
        have eq := double (t := m/2) (by omega)
        rw [Nat.mul_div_cancel' two] at eq
        exact bad (by rw [eq,GrowthParity.flip (.inl rfl) pos two,h]))
      exact ⟨i+1,j,z,by rw [Nat.pow_succ',Nat.mul_assoc 2 (2^i) (3^j),Nat.mul_assoc 2 _ z,← e];omega,u⟩
    by_cases three : 3 ∣ m
    · obtain ⟨i,j,z,e,u⟩ := ih (m/3) (by omega) (by omega) (by
        intro h
        have eq := triple (t := m/3) (by omega)
        rw [Nat.mul_div_cancel' three] at eq
        exact bad (by rw [eq,GrowthParity.flip (.inr rfl) pos three,h]))
      exact ⟨i,j+1,z,by
        rw [Nat.pow_succ',Nat.mul_left_comm (2^i) 3,Nat.mul_assoc 3 _ z,← e];omega,u⟩
    refine ⟨0,0,m,by simp,?_⟩
    rw [core pos two three,bit] at bad
    by_cases five : m=5
    · exact .inl five
    by_cases eleven : m=11
    · exact .inr eleven
    simp [two,three,five,eleven,show m≠0 by omega] at bad

def pairCode (r : Nat) (parity : Bool) :=
  if r=0 then (if parity then 2 else 3) else r-1

def possible (L : Nat) :=
  List.range 13 ++ (List.range L).flatMap (fun i =>
    (List.range L).flatMap (fun j => [3*(2^i*3^j*5),3*(2^i*3^j*11)]))

private theorem possible_length (L : Nat) : (possible L).length ≤ 15*(L+1)^2 := by
  simp only [possible,List.length_append,List.length_range,List.length_flatMap,
    List.length_cons,List.length_nil,List.map_const',List.sum_replicate_nat]
  have low := Nat.pow_le_pow_left (by omega : L ≤ L+1) 2
  have pos : 0 < (L+1)^2 := Nat.pow_pos (by omega)
  rw [Nat.pow_two L] at low
  rw [← Nat.mul_assoc]
  omega

private theorem possible_mem {i t z L : Nat} (lt : m < 2^L)
    (e : m=3*(2^i*3^t*z)) (oddCore : z=5 ∨ z=11) : m ∈ possible L := by
  have high : 2^i*3^t ≤ m := by
    rw [e]
    have := Nat.le_mul_of_pos_right (2^i*3^t) (by omega : 0 < z)
    omega
  have a := Nat.le_mul_of_pos_right (2^i) (Nat.pow_pos (n := t) (by decide : 0 < 3))
  have d := Nat.le_mul_of_pos_left (3^t) (Nat.pow_pos (n := i) (by decide : 0 < 2))
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
  have il := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2^i < 2^L)
  have tl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2^t < 2^L)
  unfold possible
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr il,
    List.mem_flatMap.mpr ⟨t,List.mem_range.mpr tl,?_⟩⟩
  rcases oddCore with rfl|rfl <;> simp [e]

theorem pair_sparse : Sparse (value 1 2) 3 pairCode := by
  refine ⟨15,2,?_⟩
  intro j
  let es := (possible j).filter (fun n => decide (n < 2^j))
  refine ⟨es,Nat.le_trans (List.length_filter_le _ _) (possible_length j),?_,?_⟩
  · intro n mem
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  intro n pos cap no
  have outside : n ∉ possible j := fun hit => no (List.mem_filter.mpr ⟨hit,decide_eq_true cap⟩)
  have big : 13 ≤ n := by
    apply Nat.le_of_not_gt
    intro small
    exact outside (List.mem_append_left _ (List.mem_range.mpr small))
  rw [PairExample.formula]
  by_cases dv : 3 ∣ n
  · have correct : bit (n/3)=odd (n/3) := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨i,t,z,eq,u⟩ := exceptional (by omega : 0 < n/3) bad
      exact outside (possible_mem cap (by rw [← eq,Nat.mul_div_cancel' dv]) u)
    rw [IMark.Pair.high big dv,correct,GrowthParity.flip (.inr rfl) pos dv,pairCode,
      ite_eq_left (Nat.mod_eq_zero_of_dvd dv)]
    cases odd (n/3) <;> rfl
  rw [IMark.Pair.low big dv,pairCode,ite_eq_right (by omega : n%3 ≠ 0)]

/-- Exact growth order on *all* heaps, with no assumptions about stars. -/
theorem pair_values (hb : 1 < b) (parts : Split b c) (a : Admits b c) :
    PrefixOrder (value 1 2) b c 3 2 :=
  pair_sparse.sharp hb parts a (by decide)

/-- A common sharp exponent for the two-prime arithmetic word and the
entire game value word, for every input base b. -/
theorem unconditional (hb : 1 < b) :
    ∃ c, Split b c ∧ Admits b c ∧ PrefixOrder (fun n => (odd n).toNat) b c 0 1 ∧
      PrefixOrder (value 1 2) b c 3 2 := by
  obtain ⟨c,parts,a⟩ := decompose (by omega : 0 < b)
  exact ⟨c,parts,a,valuation hb parts a,pair_values hb parts a⟩

end IMark.Long.OffsetGrid.StateCost
