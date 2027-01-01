import IMark.Research.RayLetterHoles

/-!
# Unconditional finite tests for both original starred games

Let X=(b²c)^k. Only indices m with X/2 < A*m < X and 6 not dividing
m are tested. The predictor need only distinguish true scores one and
two there and may even make a specified list of mistakes. A=1 reads
the index, A=5 the heap. All inequalities are independent of convergence.
-/

namespace IMark.Long.OffsetGrid.StateCost

open Rank GrowthParity GrowthBits GrowthCost Density Complexity WeightBase

variable {u v A b c k N X : Nat} {F f : Nat → Nat} {wrong : List Nat}

def ReadsLate (u v A X : Nat) (F f : Nat → Nat) (wrong : List Nat) :=
  ∀ m, 0 < m → X < 2*(A*m) → A*m < X → Probe m → A*m ∉ wrong →
    value u v (5*m)=1 ∨ value u v (5*m)=2 → F (A*m)=f (value u v (5*m))

private theorem pay (hb : 1 < b) (a : Admits b c) (pick : A=1 ∨ A=5)
    (M : DigitMachine b N F) (sep : f 1 ≠ f 2)
    (test : ReadsLate u v A ((b^2*c)^k) F f wrong) (exceptions : List Nat)
    (good : ∀ m, 0 < m → (b^2*c)^k < 2*(A*m) → A*m < (b^2*c)^k → Probe m →
      A*m ∉ exceptions → value u v (5*m)=symbol (odd m)) :
    (b*c)^k ≤ charge A*(N+wrong.length+exceptions.length) := by
  have unequal : f (symbol false) ≠ f (symbol true) := sep
  rw [Nat.add_assoc N,← List.length_append]
  apply tradeoff_late (f := fun z => f (symbol z)) hb a (by omega) M (wrong++exceptions) unequal k
  intro m pos lo hi pure clear
  have left : A*m ∉ wrong := fun hit => clear (List.mem_append_left _ hit)
  have right : A*m ∉ exceptions := fun hit => clear (List.mem_append_right _ hit)
  have truth := good m pos lo hi pure right
  have score : value u v (5*m)=1 ∨ value u v (5*m)=2 := by
    rw [truth];cases odd m <;> decide
  rw [test m pos lo hi pure left score,truth,odd_unit (by omega : 0 < A) (by omega) (by omega) pos]

/-- Charge every erroneous centre once, whether its cause is local or inherited. -/
theorem numeric_tradeoff (hb : 1 < b) (a : Admits b c) (pick : A=1 ∨ A=5)
    (M : DigitMachine b N F) (sep : f 1 ≠ f 2)
    (test : ReadsLate u v A ((b^2*c)^k) F f wrong) :
    (b*c)^k ≤ charge A*(N+wrong.length+total (error u v) 1 (((b^2*c)^k-1)/A)) := by
  let X := (b^2*c)^k
  let es := hits u v A ((X-1)/A)
  have size : es.length=total (error u v) 1 ((X-1)/A) := by
    rw [show es=hits u v A ((X-1)/A) by rfl,hits,List.length_map,bad_count]
  rw [← size]
  apply pay hb a pick M sep test
  intro m pos _ cap _ no
  apply exact_of_no_error
  intro e
  have le : m ≤ (X-1)/A := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < A),Nat.mul_comm]
    unfold X;omega
  exact no (List.mem_map.mpr ⟨m,mem_bad.mpr ⟨pos,by omega,e⟩,rfl⟩)

/-- Charge missing losing flanks *without* any logarithmic factor for
their possible descendants. Only this version uses the game rule. -/
theorem flank_tradeoff (g : Star u v) (hb : 1 < b) (a : Admits b c) (pick : A=1 ∨ A=5)
    (M : DigitMachine b N F) (sep : f 1 ≠ f 2)
    (test : ReadsLate u v A ((b^2*c)^k) F f wrong) :
    (b*c)^k ≤ charge A*(N+wrong.length+2*total (missed u v) 1 (((b^2*c)^k-1)/A)) := by
  rw [← images_size]
  exact pay hb a pick M sep test _
    (fun _ pos lo hi pure clear => outside g (by omega) pos pure lo hi clear)

/-- In particular a prefix machine for G(5m) must use many states or
encounter many indices with a nonzero subtraction follower. -/
theorem centres (g : Star u v) (hb : 1 < b) (a : Admits b c)
    (M : DigitMachine b N F) (k : Nat)
    (read : ∀ m, 0 < m → m < (b^2*c)^k → F m=value u v (5*m)) :
    (b*c)^k ≤ 1944*(N+2*total (missed u v) 1 ((b^2*c)^k-1)) := by
  have exact : ReadsLate u v 1 ((b^2*c)^k) F id [] := by
    intro m pos _ cap _ _ _
    simpa using read m pos (by omega)
  simpa [charge] using flank_tradeoff g hb a (.inl rfl) M (by decide : id 1 ≠ id 2) exact

end IMark.Long.OffsetGrid.StateCost
