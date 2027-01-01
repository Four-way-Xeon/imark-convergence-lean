import IMark.Research.Sparse
import IMark.Research.Baseline17Model

/-!
# Unconditional proportions in one common arithmetic progression

The count is over indices 0 through N, not over all heap sizes.
For the first game it counts winning heaps 30*n+17, and for the
second it counts losing heaps 30*n+17. No convergence hypothesis
is used in either bound.
-/

namespace IMark.Long.Baseline17

variable {u N : Nat}

def samples (u N : Nat) := (List.range (N+1)).filter fun i => decide (Typical u i)
def count (u N : Nat) := (samples u N).length
def first (u : Nat) := if u = 1 then 2 else 0

private theorem initial (h : u = 1 ∨ u = 2) : Typical u (first u) := by
  rcases h with rfl|rfl
  · have ok := Sparse.base_sound (u := 1) (v := 4) (n := 78) (x := 0x1290a490a5294a4a10a5)
      (by decide) (by decide) (by decide +kernel)
    change value 1 4 77 ≠ 0
    intro bad
    exact (by decide +kernel : ¬ (0x1290a490a5294a4a10a5 : Nat).testBit 77 = true)
      ((ok 77 (by decide)).mpr bad)
  · have ok := Sparse.base_sound (u := 2) (v := 3) (n := 18) (x := 0x30863)
      (by decide) (by decide) (by decide +kernel)
    change value 2 3 17 = 0
    exact (ok 17 (by decide)).mp (by decide +kernel)

private theorem not_first (h : u = 1 ∨ u = 2) (i : Nat) :
    i+1 ∉ indices u (first u) := by
  have all : (scales u).all (fun a => (first u+delta u a)/a ≤ 8) = true := by
    rcases h with rfl|rfl <;> decide +kernel
  intro hm
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
  have := of_decide_eq_true (List.all_eq_true.mp all a ha)
  omega

theorem estimate (h : u = 1 ∨ u = 2) (hN : first u ≤ N) :
    (N-extra u)/cap u-8 + (scales u).length ≤ (scales u).length * count u N := by
  let L := (N-extra u)/cap u-8
  let all := samples u N
  let hits := all.filter fun m => m != first u
  let seen := hits.flatMap fun m => (indices u m).map (·-1)
  have cp : 0 < cap u := by unfold cap; split <;> decide
  have sub : List.range L ⊆ seen := by
    intro i hi
    have fit : i+1+8 ≤ (N-extra u)/cap u := by
      have e := List.mem_range.mp hi
      unfold L at e
      omega
    obtain ⟨m,_,hm,flag,mem⟩ := cover h (i+1)
    have upper := (Nat.le_div_iff_mul_le cp).mp fit
    rw [Nat.mul_comm] at upper
    have := Nat.mul_pos cp (by omega : 0 < i+1+8)
    have in_range : m ≤ N := by omega
    have ne : m ≠ first u := by
      intro eq
      rw [eq] at mem
      exact not_first h i mem
    refine List.mem_flatMap.mpr ⟨m,List.mem_filter.mpr ⟨?_,by simpa using ne⟩,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true flag⟩
    · exact List.mem_map.mpr ⟨i+1,mem,by omega⟩
  have incl : first u :: hits ⊆ all := by
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true (initial h)⟩
    exact (List.mem_filter.mp hx).1
  have unique : (first u :: hits).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp [hits],(List.nodup_range.filter _).filter _⟩
  have size : seen.length = hits.length * (scales u).length := by
    simp only [seen,indices,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat]
  have lower : L ≤ hits.length * (scales u).length := by
    rw [← size]
    simpa only [List.length_range] using
      (List.nodup_range (n := L)).length_le_of_subset sub
  have total := Nat.mul_le_mul_right (scales u).length (unique.length_le_of_subset incl)
  rw [List.length_cons,Nat.succ_mul] at total
  rw [Nat.mul_comm (scales u).length (count u N)]
  exact Nat.le_trans (Nat.add_le_add_right lower _) total

/-- At least one in 1008 indices is a win in the first game, in
every prefix that includes its first winning sample. -/
theorem density14 (h : 2 ≤ N) : N+1 ≤ 1008*count 1 N := by
  have e : (N-2)/72-8+14 ≤ 14*count 1 N := estimate (u := 1) (N := N) (.inl rfl) h
  omega

/-- At least one in 264384 indices is a loss in the second game. -/
theorem density23 (N : Nat) : N+1 ≤ 264384*count 2 N := by
  have e : (N-5)/7776-8+34 ≤ 34*count 2 N := estimate (u := 2) (N := N) (.inr rfl) (Nat.zero_le N)
  omega

end IMark.Long.Baseline17
