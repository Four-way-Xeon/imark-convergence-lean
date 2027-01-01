import IMark.Research.Transfer14Single60
import IMark.Research.TripleBands
import IMark.Research.Sparse

/-!
# A positive lower frequency for the step-sixty test under a paper bound

Every sufficiently late triple can be charged to a hit on one of
five scales. At most 39 possible triple indices per scale correspond
to a given hit. The first hit at index zero absorbs the initial terms.
-/

namespace IMark.Long.Train.Single60

open Rank IMark.Ternary

variable {u v c N : Nat}

private def candidates (j : Nat) : List Nat :=
  [2,4,6,12,36].flatMap fun d => (List.range 39).map fun t => d*j+t-12

private theorem num_candidates (j : Nat) : (candidates j).length = 195 := by
  simp [candidates]

private theorem initial (g : Star u v) : Hit u v 0 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := Sparse.base_sound (u := 1) (v := 4) (n := 64) (x := 0xa490a5294a4a10a5)
      (by decide) (by decide) (by decide +kernel)
    exact fun z => (by decide +kernel : ¬ (0xa490a5294a4a10a5 : Nat).testBit 24 = true)
      ((h 24 (by decide)).mpr z)
  have h := Sparse.base_sound (u := 2) (v := 3) (n := 64) (x := 0xc606318c6230863)
    (by decide) (by decide) (by decide +kernel)
  exact fun z => (by decide +kernel : ¬ (0xc606318c6230863 : Nat).testBit 48 = true)
    ((h 48 (by decide)).mpr z)

/-- The comparison of the two finite prefixes is unconditional. -/
theorem compare (g : Star u v) (N : Nat) :
    tally (Triple u v) N ≤ 200*tally (Hit u v) N := by
  let src := (List.range N).filter fun i => decide (Triple u v i)
  let dst := (List.range N).filter fun i => decide (Hit u v i)
  change src.length ≤ 200*dst.length
  by_cases zero : N = 0
  · simp [src,zero]
  have pos : 0 < dst.length := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega : 0 < N),decide_eq_true (initial g)⟩)
  by_cases small : N < 13
  · have cap : src.length ≤ N := by
      unfold src
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    omega
  let cover := List.range 5 ++ dst.flatMap candidates
  have sub : src ⊆ cover := by
    intro i hi
    obtain ⟨mem,h⟩ := List.mem_filter.mp hi
    have lt := List.mem_range.mp mem
    apply List.mem_append.mpr
    by_cases early : i < 5
    · exact .inl (List.mem_range.mpr early)
    obtain ⟨d,j,kind,lo,up,hit⟩ := locate g (by omega) (of_decide_eq_true h)
    have bound : 2*j ≤ d*j := Nat.mul_le_mul_right j (by simp at kind; omega)
    right
    refine List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true hit⟩,?_⟩
    exact List.mem_flatMap.mpr ⟨d,kind,List.mem_map.mpr
      ⟨i+12-d*j,List.mem_range.mpr (by omega),by omega⟩⟩
  have nd : src.Nodup := List.nodup_range.filter _
  have size : cover.length = 5+195*dst.length := by
    simp only [cover,List.length_append,List.length_range,List.length_flatMap,
      num_candidates,List.map_const',List.sum_replicate_nat]
    <;> omega
  have := nd.length_le_of_subset sub
  omega

theorem count (g : Star u v) (hc : PaperBound u v c) (N : Nat) :
    N/(200*Bands.width v c) ≤ tally (Hit u v) N := by
  have h := Nat.le_trans (Bands.count g hc N) (compare g N)
  rw [Nat.mul_comm,← Nat.div_div_eq_div_mul]
  omega

theorem density (g : Star u v) (hc : PaperBound u v c) : LowerDensity (Hit u v) := by
  obtain ⟨D,M,pos,h⟩ := Bands.density g hc
  refine ⟨D*200,M,Nat.mul_pos pos (by decide : 0 < 200),?_⟩
  intro N hn
  rw [Nat.mul_assoc]
  exact Nat.le_trans (h N hn) (Nat.mul_le_mul_left D (compare g N))

theorem no_bound (g : Star u v) (sparse : ¬ LowerDensity (Hit u v)) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,h⟩
  exact sparse (density g h)

end IMark.Long.Train.Single60
