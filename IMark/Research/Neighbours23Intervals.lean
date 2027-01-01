import IMark.Research.Neighbours23Residual

/-!
# An upper density test with no projection weight hypothesis

For a step prime to five the finite alternative has two possible
translations. Count them on two different intervals of equal length.
At least one interval must contain enough losing terms. The threshold
depends on the step, with no dependence on the first occurrence.
-/

namespace IMark.Long.Neighbours23.Reverse

open Residual.Count (total table table_in table_sum table_pos select)

variable {D δ a d A H : Nat}

/-- The density denominator for a single step. -/
def denominator (D : Nat) := 3*rangeLimit D*((rangeLimit D).log2+1)

private def successes (D δ a H d : Nat) :=
  ((List.range H).filter fun j => decide (Signal D δ (d*(a+j))))

/-- The two possible intervals have the same length. If a term is
reached both ways, charging it once per interval suffices. -/
private theorem charge (hd : 0 < d) (start : δ ≤ a) (D H : Nat) :
    (successes D δ a H d).length ≤ total D (d*a) (d*H) + total D (d*a-δ) (d*H) := by
  let window := fun b => (List.range (d*H)).filter fun j => decide (Z (D*(b+j)-1))
  have nd : (successes D δ a H d).Nodup := List.filter_sublist.nodup List.nodup_range
  have unique : ((successes D δ a H d).map (d*·)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne] at nd
    exact nd.imp fun neq e => neq (Nat.eq_of_mul_eq_mul_left hd e)
  have sub : (successes D δ a H d).map (d*·) ⊆ window (d*a) ++ window (d*a-δ) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,t⟩ := List.mem_filter.mp hj
    have bound := List.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (List.mem_range.mp b) hd)
    have sig := of_decide_eq_true t
    rw [Nat.mul_add] at sig
    rw [List.mem_append]
    rcases sig with z|⟨_,z⟩
    · exact .inl (List.mem_filter.mpr ⟨bound,decide_eq_true z⟩)
    have le := Nat.le_mul_of_pos_left a hd
    rw [show d*a+d*j-δ = d*a-δ+d*j by omega] at z
    exact .inr (List.mem_filter.mpr ⟨bound,decide_eq_true z⟩)
  simpa only [total,window,List.length_map,List.length_append] using unique.length_le_of_subset sub

/-- An entire interval of successful searches forces high density
on an interval at least as long, beginning no earlier than A. -/
theorem recover_density (pos : 0 < H) (lo : A+δ ≤ a)
    (run : ∀ j, j < H → Seen D δ (a+j)) :
    ∃ b L, A ≤ b ∧ H ≤ L ∧ L ≤ denominator D * total D b L := by
  let s := Residual.Count.table (rangeLimit D)
  let f := successes D δ a H
  have sub : List.range H ⊆ s.flatMap f := by
    intro j hj
    obtain ⟨i,k,bound,z⟩ := run j (List.mem_range.mp hj)
    exact List.mem_flatMap.mpr ⟨_,table_in bound,List.mem_filter.mpr ⟨hj,decide_eq_true z⟩⟩
  have bound : H ≤ (s.flatMap f).length := by
    simpa only [List.length_range] using List.nodup_range.length_le_of_subset sub
  obtain ⟨d,mem,amount⟩ := Residual.Count.select s f pos bound
  have hd := table_pos mem
  have ge := Nat.le_mul_of_pos_left a hd
  have longEnough := Nat.le_mul_of_pos_left H hd
  have combined : 2*(d*H) ≤ denominator D * (total D (d*a) (d*H) +
      total D (d*a-δ) (d*H)) := by
    apply Nat.le_trans (Nat.mul_le_mul_left 2 amount)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (table_sum _) (charge hd (by omega : δ ≤ a) D H)
  rw [Nat.mul_add] at combined
  by_cases good : d*H ≤ denominator D * total D (d*a) (d*H)
  · exact ⟨d*a,d*H,by omega,longEnough,good⟩
  exact ⟨d*a-δ,d*H,by omega,longEnough,by omega⟩

/-- A single positive step prime to five suffices. A strict upper
estimate on all sufficiently long and late intervals yields a common
bound on the full numerical computation. -/
theorem uniform_of_sparse_left (hd : ¬ 5 ∣ D)
    (sparse : ∀ b L, A ≤ b → H < L → denominator D * total D b L < L) :
    PaperBound 2 3 (12*(12*D*(A+48363720+H+2))+749) := by
  obtain ⟨δ,small,_,rule⟩ := finite_alternative hd
  apply uniform_of_misses (A := A+48363720) (L := H) (by omega : 0 < D) rule
  intro a late
  apply Classical.byContradiction
  intro none
  have all (j : Nat) (hj : j < H+1) : Seen D δ (a+j) := by
    apply Classical.byContradiction
    exact fun miss => none ⟨j,by omega,miss⟩
  obtain ⟨b,L,lo,hi,bound⟩ := recover_density (Nat.succ_pos H) (by omega : A+δ ≤ a) all
  exact Nat.not_le_of_lt (sparse b L lo hi) bound

/-- Conversely, failure at all starting times is not required.
Negating a common bound alone forces these dense intervals. -/
theorem dense_if_no_bound (hd : ¬ 5 ∣ D) (fail : ¬ ∃ c, PaperBound 2 3 c) (A H : Nat) :
    ∃ b L, A ≤ b ∧ H < L ∧ L ≤ denominator D * total D b L := by
  apply Classical.byContradiction
  intro none
  exact fail ⟨_,uniform_of_sparse_left (A := A) (H := H) hd
    (fun b L lo hi => Nat.lt_of_not_ge (fun le => none ⟨b,L,lo,hi,le⟩))⟩

end IMark.Long.Neighbours23.Reverse
