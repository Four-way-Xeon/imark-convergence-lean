import IMark.Research.Sample30
import IMark.Research.UniformMultiples

/-!
# A uniform bound forces positive lower density in each progression

Every sufficiently late interval of R consecutive centre indices
contains d*m, for some d in {1,2,3} and some losing centre 5*m.
The two sample tests give a winning index p close to a*m/36.
Multiplying p+1 by 108*d/a recovers 3*d*m with a bounded error.
Only nine or eleven different multipliers are needed.

Leaving 267 untested indices between intervals makes the recovered
numbers distinct. This gives a finite-prefix inequality for every N
and a linear denominator in the hypothetical settling bound.
-/

namespace IMark.Long.Sample30

open Neighbours23 (Z)
open MultipleDensity (centre_window)

variable {h a d m n c : Nat}

def cap (h : Nat) := if h = 17 then 12 else 54

def tags (h : Nat) : List Nat :=
  if h = 17 then [9,18,27,36,54,72,81,108,162]
  else [2,4,6,8,12,18,36,54,72,108,162]

def gap (c : Nat) := (c-3)/5+268

/-- All winning indices through N, including N itself when it wins. -/
def winners (h N : Nat) :=
  (List.range (N+1)).filter fun i => decide (¬ Z (30*i+h))

def count (h N : Nat) := (winners h N).length

private def images (h N : Nat) :=
  (winners h N).flatMap fun p => (tags h).map fun t => t*(p+1)

private theorem image_length (h N : Nat) :
    (images h N).length = (tags h).length * count h N := by
  simp only [images, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, count, Nat.mul_comm]

private theorem scale_bounds (hh : h = 17 ∨ h = 23) (ha : a ∈ scales h) :
    2 ≤ a ∧ a ≤ cap h := by
  rcases hh with rfl|rfl <;> simp [scales,cap] at ha ⊢ <;> omega

private theorem tag (hh : h = 17 ∨ h = 23) (ha : a ∈ scales h)
    (hd : 1 ≤ d) (hu : d ≤ 3) : ∃ t, t ∈ tags h ∧ t*a = 108*d ∧ t ≤ 162 := by
  refine ⟨108*d/a, ?_⟩
  have cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hh with rfl | rfl
  · simp [scales] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases cases with rfl|rfl|rfl <;> decide
  · simp [scales] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases cases with rfl|rfl|rfl <;> decide

private theorem recover (hh : h = 17 ∨ h = 23) (hd : 1 ≤ d) (hu : d ≤ 3)
    (hm : 288 ≤ m) (hit : Z (5*m)) (N : Nat) (le : m/36+1 ≤ N/cap h) :
    ∃ y, y ∈ images h N ∧ 3*(d*m) ≤ y+315 ∧ y ≤ 3*(d*m)+486 := by
  obtain ⟨a,ha,j,hj,win⟩ := at_center hh hm hit
  have lim := scale_bounds hh ha
  obtain ⟨t,ht,eq,small⟩ := tag hh ha hd hu
  let p := a*(m/36)+j-1
  have bound : p ≤ N := by
    have hi := Nat.mul_le_mul lim.2 le
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (cap h)] at hi
    have := Nat.div_mul_le_self N (cap h)
    unfold p
    omega
  have member : p ∈ winners h N := List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true win⟩
  refine ⟨t*(p+1),List.mem_flatMap.mpr ⟨p,member,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,?_⟩
  have pos := Nat.mul_pos (by omega : 0 < a) (by omega : 0 < m/36)
  have hi := Nat.mul_le_mul_left t hj
  rw [Nat.mul_add,Nat.mul_one,eq] at hi
  rw [show p+1 = a*(m/36)+j by unfold p; omega,Nat.mul_add,← Nat.mul_assoc t a,eq]
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl|rfl|rfl <;> omega

theorem density (hh : h = 17 ∨ h = 23) (hc : PaperBound 2 3 c) (N : Nat) :
    (36*(N/cap h)-899)/gap c ≤ (tags h).length * count h N := by
  let Q := gap c
  let L := (36*(N/cap h)-899)/Q
  have pick (i : Nat) : ∃ y, i < L → y ∈ images h N ∧
      3*(863+i*Q) < y+315 ∧ y ≤ 3*(863+i*Q+(Q-267))+486 := by
    obtain ⟨m,d,_,hd,hu,lo,hi,hit⟩ :=
      centre_window (Or.inr ⟨rfl,rfl⟩ : Rank.Star 2 3) hc (863+i*Q)
    have width : (c-3)/5+1 = Q-267 := by unfold Q gap; omega
    rw [width] at hi
    have big : 288 ≤ m := by
      have := Nat.mul_le_mul_right m hu
      omega
    have pick' : ∃ y, m/36+1 ≤ N/cap h →
        y ∈ images h N ∧ 3*(d*m) ≤ y+315 ∧ y ≤ 3*(d*m)+486 := by
      by_cases small : m/36+1 ≤ N/cap h
      · obtain ⟨y,g⟩ := recover hh hd hu big hit N small
        exact ⟨y,fun _ => g⟩
      exact ⟨0,fun z => False.elim (small z)⟩
    obtain ⟨y,hy⟩ := pick'
    refine ⟨y,?_⟩
    intro lt
    have fit : (i+1)*Q ≤ 36*(N/cap h)-899 :=
      (Nat.le_div_iff_mul_le (by unfold Q gap; omega)).mp lt
    rw [Nat.succ_mul] at fit
    have := Nat.le_mul_of_pos_left m hd
    have := hy (by omega)
    exact ⟨this.1,by omega,by omega⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  let visits := (List.range L).map f
  have unique : visits.Nodup := by
    unfold visits
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    have upper := (hf i hi).2.2
    have lower := (hf j hj).2.1
    have apart := Nat.mul_le_mul_right Q (show i+1 ≤ j from ij)
    rw [Nat.succ_mul] at apart
    have : 268 ≤ Q := by unfold Q gap; omega
    omega
  have sub : visits ⊆ images h N := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (hf i (List.mem_range.mp hi)).1
  rw [← image_length]
  simpa only [visits,List.length_map,List.length_range] using unique.length_le_of_subset sub

theorem density17 (hc : PaperBound 2 3 c) (N : Nat) :
    (36*(N/12)-899)/gap c ≤ 9*count 17 N :=
  density (.inl rfl) hc N

theorem density23 (hc : PaperBound 2 3 c) (N : Nat) :
    (36*(N/54)-899)/gap c ≤ 11*count 23 N :=
  density (.inr rfl) hc N

/-- A natural-number formulation of zero lower density. -/
def Thin (h : Nat) := ∀ L, ∃ N, L*(count h N+1) < N

theorem no_uniform_of_thin (hh : h = 17 ∨ h = 23) (thin : Thin h) :
    ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  let A := cap h
  let K := (tags h).length
  let Q := gap c
  obtain ⟨N,bad⟩ := thin (A*(900+Q*(K+1)))
  let C := count h N
  have den : 0 < Q := by unfold Q gap; omega
  have pos : 0 < A := by unfold A cap; split <;> decide
  have step : (36*(N/A)-899)/Q < K*C+1 := Nat.lt_succ_of_le (density hh hc N)
  have row := (Nat.div_lt_iff_lt_mul den).mp step
  rw [Nat.mul_comm _ Q] at row
  have bound : N/A+1 ≤ (900+Q*(K+1))*(C+1) := by
    have mono := Nat.mul_le_mul_left Q (show K*C+1 ≤ (K+1)*(C+1) by
      rw [Nat.succ_mul,Nat.mul_succ]; omega)
    rw [Nat.add_mul, Nat.mul_assoc Q]
    omega
  have small : N < A*(N/A+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  rw [Nat.mul_assoc] at bad
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt small) (Nat.mul_le_mul_left A bound)) bad

end IMark.Long.Sample30
