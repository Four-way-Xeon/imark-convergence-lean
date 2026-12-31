import IMark.Research.FirstGridGap
import IMark.Research.TernaryAutomatic

/-!
# A necessary lower density of starts

A projected start occurs in every interval of `span c + 1` integers.
A single start can supply at most twenty distinct projections.
-/

namespace IMark.Long.FirstGrid

open IMark.Ternary

variable {u v N c : Nat}

instance : DecidablePred (Start u v) := fun n => by unfold Start Z; infer_instance

/-- A finite-prefix bound, valid also below the first complete interval. -/
theorem count_lower (g : Rules u v) (hc : PaperBound u v c) (N : Nat) :
    N/(span c+1) ≤ 20*tally (Start u v) N := by
  let W := span c+1
  let k := N/W
  let hits := (List.range N).filter fun n => decide (Start u v n)
  let cover := divisors.flatMap fun d => hits.map fun n => d*n
  have pick (i : Nat) : ∃ t, i*W ≤ t ∧ t < (i+1)*W ∧ Projected u v t := by
    obtain ⟨t,lo,hi,h⟩ := projected_gap g hc (i*W)
    exact ⟨t,lo,by rw [Nat.succ_mul]; change t < i*W+(span c+1); omega,h⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  let events := (List.range k).map f
  have nd : events.Nodup := by
    unfold events
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.getElem_map,List.getElem_range]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hf i).2.1 (Nat.le_trans
      (Nat.mul_le_mul_right W ij) (hf j).1))
  have sub : events ⊆ cover := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have ix := List.mem_range.mp hi
    obtain ⟨_,up,d,n,hd,hs,eq⟩ := hf i
    have hn : n < N := by
      have a := Nat.le_mul_of_pos_left n (divisor_range hd).1
      have b := Nat.mul_le_mul_right W ix
      have q : k*W ≤ N := Nat.div_mul_le_self _ _
      exact Nat.lt_of_le_of_lt (eq.symm ▸ a : n ≤ f i) (Nat.lt_of_lt_of_le up (Nat.le_trans b q))
    refine List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨n,?_,eq.symm⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hn,decide_eq_true hs⟩
  have size : cover.length = 20*tally (Start u v) N := by
    simp only [cover,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
    rfl
  have result := nd.length_le_of_subset sub
  rw [size] at result
  simpa only [events,List.length_map,List.length_range] using result

/-- A positive proportion is required among the original heaps. -/
theorem density (g : Rules u v) (hc : PaperBound u v c) : LowerDensity (Start u v) := by
  let W := span c+1
  have pos : 0 < W := Nat.zero_lt_succ _
  refine ⟨W*40,W,Nat.mul_pos pos (by decide),?_⟩
  intro N hN
  have a := Nat.lt_mul_div_succ N pos
  have b := Nat.le_div_iff_mul_le pos |>.mpr (by simpa only [Nat.one_mul] using hN :
    1*W ≤ N)
  have e : N/W ≤ 20*tally (Start u v) N := count_lower g hc N
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.le_of_lt a) (Nat.mul_le_mul_left W (by omega))

theorem no_bound_of_sparse (g : Rules u v) (h : ¬ LowerDensity (Start u v)) : ¬ ∃ c, PaperBound u v c :=
  fun ⟨_,hc⟩ => h (density g hc)

end IMark.Long.FirstGrid
