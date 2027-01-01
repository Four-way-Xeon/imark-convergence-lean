import IMark.Research.RayWeightQuadratic

/-!
# Quadratically many different factors from one quadratic weight

A single weight at least 2000L² forces at least floor(L/2701)²
different factors of length L. The separating positions
all lie on one fixed column and reveal exactly the values 1 and 2.
-/

namespace IMark.Long.OffsetGrid.WeightPair

open Rank Complexity

variable {u v x n L : Nat} {f : Nat → Nat}

theorem distinct (g : Star u v) (hn : 0 < n) (sep : f 1 ≠ f 2)
    (high : 14400000000*n^2 ≤ weight u v x) :
    ∃ a, 0 < a ∧ a%5=x%5 ∧ a+18000*n^2 < x ∧
      ∀ i j, i < j → j < n^2 → ∃ r, 0 < r ∧ r ≤ 2700*n ∧ 5 ∣ r ∧
        f (value u v (a+30*i+r)) ≠ f (value u v (a+30*j+r)) := by
  have eq : (6*n)^2=36*n^2 := by rw [Nat.mul_pow]
  obtain ⟨a,lo,res,far,room⟩ := large (x := x) g (by omega : 0 < 6*n) (by rw [eq];omega)
  refine ⟨a,lo,res,by rw [eq] at far;omega,?_⟩
  intro i j lt cap
  let H := 30*(j-i)
  obtain ⟨m,l,h,r,bad⟩ := mismatch (y := a+30*i) (H := H) g room (by omega)
    (by omega) (by rw [eq];omega) (by omega) (by unfold H;omega)
    (by rw [eq];unfold H;omega) (Nat.dvd_mul_right _ _) sep
  refine ⟨m-(a+30*i),by omega,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega),show a+30*j+(m-(a+30*i))=m+H by unfold H;omega]
  exact bad

theorem many (g : Star u v) (high : 14400000000*n^2 ≤ weight u v x)
    (wide : 2700*n < L) : n^2 ≤ factorCount u v L := by
  by_cases zero : n=0
  · simp [zero]
  obtain ⟨a,_,_,_,different⟩ := distinct (f := id) g (by omega) (by decide) high
  let key (i : Nat) := blockId u v L (a+30*i)
  have unique : ((List.range (n^2)).map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt same
    obtain ⟨r,_,h,_,ne⟩ := different i j lt (List.mem_range.mp hj)
    exact ne (blockId_eq_iff.mp same r (by omega))
  have sub : (List.range (n^2)).map key ⊆ dictionary u v L := by
    intro z mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact mem_dictionary.mpr ⟨_,rfl⟩
  simpa [factorCount] using unique.length_le_of_subset sub

theorem at_length (g : Star u v) (high : 2000*L^2 ≤ weight u v x) :
    (L/2701)^2 ≤ factorCount u v L := by
  by_cases pos : 0 < L
  · apply many (x := x) g _ (by omega)
    have low := Nat.pow_le_pow_left (by omega : 2701*(L/2701) ≤ L) 2
    rw [Nat.mul_pow] at low
    omega
  simp [show L=0 by omega]

end IMark.Long.OffsetGrid.WeightPair
