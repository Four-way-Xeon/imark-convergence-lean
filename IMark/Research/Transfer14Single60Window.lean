import IMark.Research.Transfer14Single60Light
import IMark.Research.Transfer14Single60Deep
import IMark.Research.Transfer14Single60Joint
import IMark.Research.PredecessorBounds

/-!
# Bounded search on the single progression

One zero at a sufficiently late multiple of five already forces
a nonzero sample at a controlled scale. Combining this result with
the predecessor windows gives an explicit finite obstruction to
pointwise convergence, separately in the two games.
-/

namespace IMark.Long.Train.Single60

open Rank IMark.Ternary

variable {u v n k N : Nat}

/-- Unlike the shorter triple test, this needs just one centre zero. -/
theorem locate_center (g : Star u v) (hn : 260 ≤ n) (z : value u v (5*n) = 0) :
    Located u v n := by
  by_cases h : u = 1 ∨ ¬ Light.rare (5*n)
  · exact Light.ordinary g (by omega) z h
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h (.inl rfl)).elim
  exact Deep.exceptional hn z (Classical.byContradiction fun miss => h (.inr miss))

/-- Inclusive endpoint on the progression index, not the heap size. -/
def endpoint (u N : Nat) :=
  if u = 1 then 104976*N+119406 else 23328*N+26902

/-- The mere existence of a late centre, without a convergence
hypothesis, gives one sample in the corresponding finite window. -/
theorem window (g : Star u v)
    (exists_center : ∃ m, 5*(1944*N+2203) ≤ m ∧ 5 ∣ m ∧ value u v m = 0) :
    ∃ j, N ≤ j ∧ j ≤ endpoint u N ∧ Hit u v j := by
  generalize hN : 1944*N+2203 = R at exists_center
  have one : ∃ n, R ≤ n ∧ n+805 ≤ 2*endpoint u N+1 ∧ value u v (5*n) = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨_,l,h,⟨m,rfl⟩,z⟩ := (Predecessor.window14 _).mp exists_center
      exact ⟨m,by omega,by rw [endpoint,ite_eq_left rfl]; omega,z⟩
    obtain ⟨_,l,h,⟨m,rfl⟩,z⟩ := (Predecessor.window23 _).mp exists_center
    exact ⟨m,by omega,by rw [endpoint,ite_eq_right (by decide)]; omega,z⟩
  obtain ⟨n,l,t,z⟩ := one
  obtain ⟨d,j,a,b,lo,hi,hit⟩ := locate_center g (by omega) z
  have := Nat.mul_le_mul_right j a
  have := Nat.mul_le_mul_right j b
  exact ⟨j,by omega,by omega,hit⟩

theorem next (g : Star u v) (p : Pointwise u v) (N : Nat) :
    ∃ j, N ≤ j ∧ j ≤ endpoint u N ∧ Hit u v j :=
  window g ((Stars.pointwise_iff_five g).mp p _)

theorem bounded_iff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ j, N ≤ j ∧ j ≤ endpoint u N ∧ Hit u v j := by
  refine ⟨next g,fun h => (pointwise_iff g).mpr ?_⟩
  intro N
  obtain ⟨j,l,_,hit⟩ := h N
  exact ⟨j,l,hit⟩

/-- A single empty finite window rules out every later centre. -/
theorem empty_window (g : Star u v)
    (miss : ∀ j, N ≤ j → j ≤ endpoint u N → value u v (60*j+24*u) = 0) :
    ∀ m, 5*(1944*N+2203) ≤ m → 5 ∣ m → value u v m ≠ 0 := by
  intro m l d z
  obtain ⟨j,a,b,h⟩ := window (N := N) g ⟨m,l,d,z⟩
  exact h (miss j a b)

/-- The permanent-disagreement alternative is equivalent to a finite
all-zero segment in this one progression. -/
theorem persistent_iff (g : Star u v) :
    (∃ a, Sparse.Persistent u v a) ↔
      ∃ N, ∀ j, N ≤ j → j ≤ endpoint u N → value u v (60*j+24*u) = 0 := by
  rw [← Sparse.not_pointwise_iff g]
  constructor
  · intro h
    obtain ⟨N,law⟩ := eventual g h
    exact ⟨N,fun j l _ => law j l⟩
  rintro ⟨N,h⟩ p
  obtain ⟨j,l,t,z⟩ := next g p N
  exact z (h j l t)

def ratio (u : Nat) := if u = 1 then 224383 else 50231

private theorem short (u : Nat) (h : 0 < N) : endpoint u N < ratio u*N := by
  unfold endpoint ratio
  split <;> omega

/-- Even without uniform convergence, pointwise convergence forces
one hit in each of k disjoint geometric intervals. -/
theorem geometric (g : Star u v) (p : Pointwise u v) (k : Nat) :
    k ≤ tally (Hit u v) (ratio u^k) := by
  have hr : 1 < ratio u := by unfold ratio; split <;> decide
  have build (r : Nat) : ∃ L : List Nat, L.Nodup ∧ L.length = r ∧
      ∀ j ∈ L, j < ratio u^r ∧ Hit u v j := by
    induction r with
    | zero => exact ⟨[],by simp⟩
    | succ r ih =>
      obtain ⟨L,nd,len,ok⟩ := ih
      obtain ⟨j,l,t,z⟩ := next g p (ratio u^r)
      have lt := Nat.lt_of_le_of_lt t (short u (Nat.pow_pos (by omega)))
      rw [← Nat.pow_succ'] at lt
      refine ⟨j::L,List.nodup_cons.mpr ⟨fun e => (Nat.not_lt.mpr l) (ok j e).1,nd⟩,
        by simp [len],?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|e
      · exact ⟨lt,z⟩
      exact ⟨Nat.lt_trans (ok x e).1 (Nat.lt_of_le_of_lt l lt),(ok x e).2⟩
  obtain ⟨L,nd,len,ok⟩ := build k
  have sub : L ⊆ (List.range (ratio u^k)).filter (fun j => decide (Hit u v j)) := by
    intro j e
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (ok j e).1,decide_eq_true (ok j e).2⟩
  have bound := nd.length_le_of_subset sub
  rw [len] at bound
  exact bound

end IMark.Long.Train.Single60
