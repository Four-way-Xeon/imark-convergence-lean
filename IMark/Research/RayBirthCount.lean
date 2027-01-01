import IMark.Research.RayBirthCriterion
import IMark.Research.SparseTwelveDensity

/-!
# Counting odd-ray starts

The twelve projections use different error intervals. For a fixed
target heap the sum of the corresponding integer slot counts is 18.
In the other direction each rise has its own earlier exception.
-/

namespace IMark.Long.Rank.Phase14.Exit

open IMark.Ternary

instance : DecidablePred Bad := fun _ => by unfold Bad Z; infer_instance

variable {s m y N c : Nat}

namespace Slots

def size (s : Nat) := (lowerSlack s+upperSlack s)/(s*60)+1

def last (s y : Nat) := (18*y+lowerSlack s)/(s*60)

def candidates (y : Nat) : List Nat := slopes.flatMap fun s =>
  (List.range (size s)).map fun i => last s y-i

theorem slot_count (y : Nat) : (candidates y).length = 18 := by
  simp only [candidates,List.length_flatMap,List.length_map,List.length_range]
  change (slopes.map size).sum = 18
  decide +kernel

theorem mem (hs : s ∈ slopes) (lo : s*(60*m) ≤ 18*y+lowerSlack s)
    (hi : 18*y ≤ s*(60*m)+upperSlack s) : m ∈ candidates y := by
  have := slope_range hs
  have pos : 0 < s*60 := by omega
  rw [←Nat.mul_assoc,Nat.mul_comm (s*60)] at lo hi
  have left : m ≤ last s y := (Nat.le_div_iff_mul_le pos).mpr lo
  have right : last s y-m < size s := by
    have cap : last s y*(s*60) ≤ 18*y+lowerSlack s := Nat.div_mul_le_self _ _
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.sub_mul]
    omega
  refine List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨_,List.mem_range.mpr right,?_⟩⟩
  exact Nat.sub_sub_self left

end Slots

theorem rise_cover (N : Nat) :
    tally (fun m => value 1 4 (60*m)=0) (N/240) ≤ 9+18*tally Rise N := by
  let src := (List.range (N/240)).filter fun m => decide (value 1 4 (60*m)=0)
  let dst := (List.range N).filter fun y => decide (Rise y)
  let cover := List.range 9 ++ dst.flatMap Slots.candidates
  have nd : src.Nodup := List.nodup_range.filter _
  have sub : src ⊆ cover := by
    intro m hm
    obtain ⟨l,z⟩ := List.mem_filter.mp hm
    rw [List.mem_range] at l
    apply List.mem_append.mpr
    by_cases small : m < 9
    · exact .inl (List.mem_range.mpr small)
    obtain ⟨y,q,_,hi,s,mem,lo,up⟩ := centre_rise (by omega : 9 ≤ m) (of_decide_eq_true z)
    exact .inr (List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true q⟩,Slots.mem mem lo up⟩)
  have size : cover.length = 9+18*dst.length := by
    simp only [cover,List.length_append,List.length_range,List.length_flatMap,
      Slots.slot_count,List.map_const',List.sum_replicate_nat]
    <;> omega
  exact size ▸ nd.length_le_of_subset sub

private def assigned (x : Nat) := if x%10=8 then x+5 else x+8

theorem rise_le_bad (N : Nat) : tally Rise N ≤ tally Bad N := by
  let src := (List.range N).filter fun i => decide (Rise i)
  let dst := (List.range N).filter fun i => decide (Bad i)
  have nd : src.Nodup := List.nodup_range.filter _
  have sub : src ⊆ dst.map assigned := by
    intro x hx
    obtain ⟨l,r⟩ := List.mem_filter.mp hx
    rw [List.mem_range] at l
    have q := of_decide_eq_true r
    have odd := q.1
    have high : 8 ≤ x := by
      by_cases e : x=3
      · subst x
        exact False.elim ((by decide +kernel : ¬ Z 3) q.2.1)
      omega
    rcases q.source high with a|a
    · exact List.mem_map.mpr ⟨x-8,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true a⟩,by unfold assigned; split <;> omega⟩
    exact List.mem_map.mpr ⟨x-5,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true a⟩,by unfold assigned; split <;> omega⟩
  have le := nd.length_le_of_subset sub
  rw [List.length_map] at le
  exact le

theorem rise_density (h : PaperBound 1 4 c) : LowerDensity Rise := by
  let W := 4677*Train.Bands.width 4 c
  have pos : 0 < W := by unfold W Train.Bands.width; omega
  refine ⟨8640*W,4800*W,by omega,?_⟩
  intro N start
  have cap : N/240/W ≤ 9+18*tally Rise N :=
    Nat.le_trans (Train.count_sixty (Or.inl ⟨rfl,rfl⟩) h (N/240)) (rise_cover N)
  rw [Nat.div_div_eq_div_mul] at cap
  have low : 20 ≤ N/(240*W) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 240*W)).mpr (by omega)
  have lt := Nat.lt_mul_div_succ N (by omega : 0 < 240*W)
  have large := Nat.mul_le_mul_left (240*W)
    (show N/(240*W)+1 ≤ 36*tally Rise N by omega)
  rw [←Nat.mul_assoc (240*W) 36,Nat.mul_comm (240*W) 36,←Nat.mul_assoc 36] at large
  exact Nat.le_trans (Nat.le_of_lt lt) large

end IMark.Long.Rank.Phase14.Exit
