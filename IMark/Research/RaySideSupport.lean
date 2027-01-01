import IMark.Research.RaySideCriterion
import IMark.Research.RayLetterPair
import IMark.Research.GrowthSides

/-!
# The numerical word in game one agrees with a fixed five-column code

If pointwise convergence fails then at all ordinary five-heap blocks,
from a fixed onset onward, the two noncentral winning values have
the same order. The other three values follow from the outcome
approximation and the parity comparison. Only polylogarithmically
many positions in each initial segment need to be corrected.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthBits GrowthCost GrowthParity Density Rank

variable {a m X n j B C : Nat} {f : Nat → Nat}

def sideCode (r : Nat) (z : Bool) :=
  if r=0 then symbol z else if r=2 then 1 else if r=3 then 2 else 0

theorem side_block (pos : 0 < m) (one : value 1 4 (5*m+2)=1)
    (ok : cost 1 4 m=0) (exact : error 1 4 m=0)
    (lo : 5*m ≤ n) (hi : n < 5*m+5) :
    value 1 4 n=sideCode (n%5) (odd n) := by
  have s : Star 1 4 := .inl ⟨rfl,rfl⟩
  have first : value 1 4 (5*m+1)=0 :=
    (ordinary ok (by omega) (by omega)).1.mpr (by unfold Matching.Ideal;omega)
  have last : value 1 4 (5*m+4)=0 :=
    (ordinary ok (by omega) (by omega)).1.mpr (by unfold Matching.Ideal;omega)
  have second : value 1 4 (5*m+3)=2 := by
    have a := sides s pos ok
    simp only [Nat.reduceSub,Nat.reduceAdd] at a
    omega
  have middle := exact_of_no_error (u := 1) (v := 4) (m := m) (by omega)
  rcases (show n=5*m ∨ n=5*m+1 ∨ n=5*m+2 ∨ n=5*m+3 ∨ n=5*m+4 by omega)
    with rfl|rfl|rfl|rfl|rfl
  · rw [middle,odd_unit (by decide : 0 < 5) (by decide) (by decide) pos]
    simp [sideCode]
  · rw [first,show (5*m+1)%5=1 by omega];rfl
  · rw [one,show (5*m+2)%5=2 by omega];rfl
  · rw [second,show (5*m+3)%5=3 by omega];rfl
  rw [last,show (5*m+4)%5=4 by omega];rfl

def positive (f : Nat → Nat) (a : Nat) : Nat → List Nat
  | 0 => []
  | x+1 => if f a=0 then positive f (a+1) x else a :: positive f (a+1) x

theorem mem_positive : m ∈ positive f a X ↔ a ≤ m ∧ m < a+X ∧ f m≠0 := by
  induction X generalizing a with
  | zero => simp [positive];omega
  | succ X ih =>
    rw [positive]
    split
    · rw [ih]
      by_cases e : m=a
      · subst m;omega
      omega
    rw [List.mem_cons,ih]
    by_cases e : m=a
    · subst m;omega
    omega

theorem positive_le (f : Nat → Nat) (a X : Nat) : (positive f a X).length ≤ total f a X := by
  induction X generalizing a with
  | zero => exact Nat.le_refl _
  | succ X ih =>
    have := ih (a+1)
    rw [positive,total]
    split
    · omega
    rw [List.length_cons]
    omega

noncomputable def flagged (B X : Nat) :=
  List.range (B+1) ++ positive (cost 1 4) 1 X ++ badList 1 4 1 X

noncomputable def altered (B X : Nat) :=
  ((flagged B X).flatMap (fun m => (List.range 5).map (fun r => 5*m+r))).filter
    (fun n => decide (n < X))

theorem outside_altered (ones : ∀ m, B ≤ m → value 1 4 (5*m+2)=1)
    (lt : n < X) (no : n ∉ altered B X) :
    value 1 4 n=sideCode (n%5) (odd n) := by
  let m := n/5
  have clean : m ∉ flagged B X := by
    intro hit
    apply no
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨m,hit,List.mem_map.mpr
      ⟨n%5,List.mem_range.mpr (by omega),by unfold m;omega⟩⟩,decide_eq_true lt⟩
  simp only [flagged,List.mem_append,List.mem_range,mem_positive,mem_bad] at clean
  have le : m ≤ n := Nat.div_le_self _ _
  have pos : 0 < m := by omega
  have late : B ≤ m := by omega
  have good : cost 1 4 m=0 := by omega
  have := error_le 1 4 m
  have exact : error 1 4 m=0 := by omega
  exact side_block pos (ones m late) good exact (by unfold m;omega) (by unfold m;omega)

private theorem amount (B C j : Nat) :
    B+1+C*(j+1)+(2+j*(j*(C*(j+1)))) ≤ (B+3+2*C)*(j+1)^3 := by
  have ln : 1 ≤ j+1 := by omega
  have cap : j+1 ≤ (j+1)^3 := by
    rw [show 3=2+1 by decide,Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have a := Nat.le_mul_of_pos_right (B+3) (by omega : 0 < (j+1)^3)
  have q := Nat.mul_le_mul_left C cap
  have d := Nat.mul_le_mul (by omega : j ≤ j+1) (Nat.mul_le_mul_right (C*(j+1))
    (by omega : j ≤ j+1))
  have e : (j+1)*((j+1)*(C*(j+1)))=C*(j+1)^3 := by rw [Nat.pow_succ,Nat.pow_two];ac_rfl
  rw [e] at d
  rw [Nat.add_mul (B+3),Nat.mul_assoc 2 C]
  omega

theorem altered_size (bound : ∀ a, total (cost 1 4) (a+1) (2^j) ≤ C*(j+1)) (B : Nat) :
    (altered B (2^j)).length ≤ (5*(B+3+2*C))*(j+1)^3 := by
  have main : (flagged B (2^j)).length ≤ (B+3+2*C)*(j+1)^3 := by
    rw [flagged,List.length_append,List.length_append,List.length_range,bad_count]
    have small := Nat.le_trans (positive_le (cost 1 4) 1 (2^j)) (bound 0)
    have e := error_cost (.inl ⟨rfl,rfl⟩ : Star 1 4) bound (Nat.le_refl _) 0
    simp only [Nat.zero_add] at e
    apply Nat.le_trans _ (amount B C j)
    omega
  unfold altered
  apply Nat.le_trans (List.length_filter_le _ _)
  simp only [List.length_flatMap,List.length_map,List.length_range,List.map_const',
    List.sum_replicate_nat]
  rw [Nat.mul_comm _ 5,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 5 main

theorem first_sparse (fail : ¬Pointwise 1 4) : Sparse (value 1 4) 5 sideCode := by
  obtain ⟨B,ones⟩ := Phase14.Tail.eventual_one fail
  obtain ⟨C,bound⟩ := local_cost (.inl ⟨rfl,rfl⟩ : Star 1 4) fail
  refine ⟨5*(B+3+2*C),3,?_⟩
  intro j
  refine ⟨altered B (2^j),altered_size (bound j _ (Nat.le_refl _)) B,?_,
    fun _ _ cap no => outside_altered ones cap no⟩
  exact fun _ hit => of_decide_eq_true (List.mem_filter.mp hit).2

end IMark.Long.OffsetGrid.StateCost
