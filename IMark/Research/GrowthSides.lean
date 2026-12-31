import IMark.Research.GrowthCost

/-!
# The true numerical values in each ordinary five-heap block

Of the four noncentral residues, two are losing. At each of the
other two, at least one subtraction option is zero, and all division
options are zero. Their values are 1 and 2 in one order or the other,
as the later heap has a legal subtraction to the earlier heap.
-/

namespace IMark.Long.GrowthCost

open Density GrowthCloud GrowthBits
open Rank (Star)

variable {u v x y m j A N : Nat}

private theorem small_mex (hs : x = 0 ∨ y = 0) {l : List Nat} (hl : ∀ z ∈ l, z = 0) :
    mex (x::y::l) = 1 ∨ mex (x::y::l) = 2 := by
  have pos : mex (x::y::l) ≠ 0 := by
    intro e
    have bad := mex_not_mem (x::y::l)
    rw [e] at bad
    exact bad (by simp only [List.mem_cons]; grind)
  by_cases h : 2 < mex (x::y::l)
  · have one := mem_of_lt_mex (show 1 < mex (x::y::l) by omega)
    have two := mem_of_lt_mex h
    simp only [List.mem_cons] at one two
    grind
  omega

theorem side (g : Star u v) (pos : 0 < m) (zero : cost u v m = 0)
    (which : x = 5*m+(3-u) ∨ x = 5*m+(2+u)) :
    value u v x = 1 ∨ value u v x = 2 := by
  have lim : u ≤ 2 ∧ v ≤ 4 := by unfold Star at g; omega
  have xlo : 5*m ≤ x ∧ x < 5*m+5 := by unfold Star at g; omega
  rw [real_follows g.pos.1 g.pos.2 0 _ (by omega)]
  apply small_mex
  · rw [(ordinary (t := x-v) zero (by omega) (by omega)).1,
      (ordinary (t := x-u) zero (by omega) (by omega)).1]
    unfold Matching.Ideal
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  intro z hit
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
  obtain ⟨d,hd,_,_,div,rfl⟩ := mem_divisions.mp ha
  have h := ordinary (t := x) zero (by omega) (by omega)
  simp at hd
  rcases hd with rfl|rfl
  · apply h.2.1.mpr
    unfold Matching.Ideal
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · apply h.2.2.mpr
    unfold Matching.Ideal
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem sides (g : Star u v) (pos : 0 < m) (zero : cost u v m = 0) :
    (value u v (5*m+(3-u)) = 1 ∧ value u v (5*m+(2+u)) = 2) ∨
    (value u v (5*m+(3-u)) = 2 ∧ value u v (5*m+(2+u)) = 1) := by
  have a := side g pos zero (.inl rfl)
  have b := side g pos zero (.inr rfl)
  have ne : value u v (5*m+(3-u)) ≠ value u v (5*m+(2+u)) := by
    intro eq
    have play := real_follows g.pos.1 g.pos.2 0 (5*m+(2+u)) (by unfold Star at g; omega)
    rw [play] at eq
    apply mex_not_mem _
    rw [← eq,List.mem_cons,List.mem_cons]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inl (congrArg _ (by omega)))
    · exact .inl (congrArg _ (by omega))
  omega

def occurs (u v j n : Nat) := if value u v n = j then 1 else 0

def expected (j m : Nat) :=
  if j = 0 then 2 else if j = 1 then 1 + GrowthParity.even m
  else if j = 2 then 2 - GrowthParity.even m else 0

theorem occurs_le (u v j n : Nat) : occurs u v j n ≤ 1 := by
  unfold occurs; split <;> decide

theorem even_le (m : Nat) : GrowthParity.even m ≤ 1 := by
  unfold GrowthParity.even; split <;> decide

theorem expected_le (j m : Nat) : expected j m ≤ 2 := by
  have := even_le m
  unfold expected
  split <;> (try split) <;> (try split) <;> omega

theorem reorder (g : Star u v) (m j : Nat) :
    total (occurs u v j) (5*m) 5 =
      occurs u v j (5*m) + occurs u v j (5*m+u) + occurs u v j (5*m+v) +
        occurs u v j (5*m+(3-u)) + occurs u v j (5*m+(2+u)) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [total,Nat.add_zero,Nat.reduceSub,Nat.reduceAdd,
      show 5*m+1+1 = 5*m+2 by omega,show 5*m+2+1 = 5*m+3 by omega,
      show 5*m+3+1 = 5*m+4 by omega] <;> omega

theorem block (g : Star u v) (pos : 0 < m) (zero : cost u v m = 0)
    (good : error u v m = 0) (j : Nat) :
    total (occurs u v j) (5*m) 5 = expected j m := by
  have size : u < 5 ∧ v < 5 := by unfold Star at g; omega
  have a : value u v (5*m+u) = 0 := (ordinary zero (by omega) (by omega)).1.mpr
    (by unfold Matching.Ideal; omega)
  have b : value u v (5*m+v) = 0 := (ordinary zero (by omega) (by omega)).1.mpr
    (by unfold Matching.Ideal; omega)
  have main := exact_of_no_error (u := u) (v := v) (m := m) (by omega)
  rw [reorder g]
  unfold occurs expected GrowthParity.even
  rw [a,b,main]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2) := by omega
  rcases sides g pos zero with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;>
    cases h : GrowthParity.odd m <;> rcases cases with rfl|rfl|rfl|⟨e₀,e₁,e₂⟩ <;>
    first | decide | simp [symbol,e₀,e₁,e₂,Ne.symm e₀,Ne.symm e₁,Ne.symm e₂]

theorem charge (g : Star u v) (pos : 0 < m) (j : Nat) :
    total (occurs u v j) (5*m) 5 ≤ expected j m + 5*(cost u v m+error u v m) ∧
    expected j m ≤ total (occurs u v j) (5*m) 5 + 5*(cost u v m+error u v m) := by
  by_cases both : cost u v m = 0 ∧ error u v m = 0
  · rw [block g pos both.1 both.2]
    omega
  have := expected_le j m
  have count : total (occurs u v j) (5*m) 5 ≤ 5*1 :=
    upper fun _ _ _ => occurs_le _ _ _ _
  omega

theorem charged (g : Star u v) (A N j : Nat) :
    let X := total (occurs u v j) (5*(A+1)) (5*N)
    let Y := total (expected j) (A+1) N
    let Z := 5*(total (cost u v) (A+1) N + total (error u v) (A+1) N)
    X ≤ Y+Z ∧ Y ≤ X+Z := by
  dsimp only
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    rw [Nat.mul_succ 5 N,Nat.add_comm (5*N),total_add,
      show 5*(A+1)+5 = 5*(A+1+1) by omega]
    rw [total.eq_2 (expected j),total.eq_2 (cost u v),total.eq_2 (error u v)]
    have := charge g (m := A+1) (by omega) j
    have := ih (A+1)
    omega

end IMark.Long.GrowthCost
