import IMark.Research.ScaleChangeInterior
import IMark.Research.RankWeightExact
import IMark.Research.Waves14
import IMark.Research.Waves23

/-!
# From a marked sample back to a losing multiple of five

A marked sample is incompatible with a high-weight neighbourhood
of radius 24 or 120 respectively. The exact minimum formula bounds
the possible multipliers in the return to a losing centre. The
argument applies to every positive sample, including small heaps.
-/

namespace IMark.Long.ScaleChange

open Rank OffsetGrid Tracks

variable {u v n m i j : Nat}

def radius (u : Nat) := if u = 1 then 24 else 120

def origin (u n : Nat) := 30*n-5*(4-u)

def choices (u : Nat) : List Nat :=
  if u = 1 then [1,2,3,4,6,8,9,12,16,18,24,27,36]
  else [1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,81,96,108,144,162,216]

private theorem conflict14 (h : Rare 1 n) (z : Waves14.Zone (origin 1 n) 24) : False := by
  have large := z.left
  have sample : Waves14.R (origin 1 n) := by
    change value 1 4 (origin 1 n+2) = 0
    change value 1 4 (30*n-13) = 0 at h
    rwa [show origin 1 n+2 = 30*n-13 by unfold origin at *; omega]
  have := ((Waves14.inheritance z).2 sample).1
  unfold origin at *
  omega

private theorem conflict23 (h : Rare 2 n) (z : Waves23.Zone (origin 2 n) 120) : False := by
  let x := origin 2 n
  have big : 600 < x := z.left
  have off : value 2 3 x ≠ 0 :=
    weight_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 120)
      (z.high x (by omega) (by omega) rfl))
  have miss : value 2 3 (x+3) ≠ 0 := by
    change value 2 3 (30*n-7) ≠ 0 at h
    rwa [show x+3 = 30*n-7 by unfold x origin at *; omega]
  have right : Waves23.R x := by
    apply Classical.byContradiction
    intro bad
    have gate := gate_of_ne (u := 2) (v := 3) (by decide) (by decide) (by omega) miss
      (by rwa [show x+3-3 = x by omega])
      (by rw [show x+3-2 = x+1 by omega]; exact bad)
    have := gate_dvd gate
    unfold x origin at *
    omega
  obtain ⟨even,left⟩ := Waves23.originR (z.trim (by decide)) right
  have half : Waves23.Zone (x/2) 60 := z.half (by change 2*(x/2) = x; omega) (by decide)
  rcases Waves23.originL half left with ⟨_,_⟩|⟨_,_,_⟩ <;> unfold x origin at * <;> omega

private theorem nearby (g : Star u v) (h : Rare u n)
    (big : 5*radius u < origin u n) :
    ∃ y, origin u n ≤ y+5*radius u ∧ y ≤ origin u n+5*radius u ∧ 5 ∣ y ∧
      weight u v y < radius u := by
  apply Classical.byContradiction
  intro no
  have high (y : Nat) (l : origin u n ≤ y+5*radius u)
      (r : y ≤ origin u n+5*radius u) (same : y%5 = origin u n%5) :
      radius u ≤ weight u v y := by
    apply Nat.le_of_not_gt
    intro low
    exact no ⟨y,l,r,by unfold origin at same; omega,low⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact conflict14 h ⟨big,high⟩
  · exact conflict23 h ⟨big,high⟩

private theorem table (g : u = 1 ∨ u = 2) (cost : 2^i*(3^j+1) ≤ 2*radius u) :
    2^i*3^j ∈ choices u := by
  have cap : 2*radius u ≤ 240 := by unfold radius; split <;> omega
  have r := Nat.le_mul_of_pos_left (3^j+1) (Nat.pow_pos (by decide : 0 < 2) (n := i))
  have l : 2^i ≤ 2^i*(3^j+1) := Nat.le_mul_of_pos_right (2^i) (Nat.succ_pos (3^j))
  have hi : i < 8 := by
    apply Nat.lt_of_not_ge
    intro a
    have := Nat.pow_le_pow_right (by decide : 0 < 2) a
    omega
  have hj : j < 6 := by
    apply Nat.lt_of_not_ge
    intro a
    have := Nat.pow_le_pow_right (by decide : 0 < 3) a
    omega
  have checked : ∀ a : Fin 8, ∀ b : Fin 6,
      2^a.val*(3^b.val+1) ≤ 2*radius u → 2^a.val*3^b.val ∈ choices u := by
    rcases g with rfl|rfl <;> decide +kernel
  exact checked ⟨i,hi⟩ ⟨j,hj⟩ cost

theorem choice_bounds (g : u = 1 ∨ u = 2) {d : Nat} (hd : d ∈ choices u) :
    1 ≤ d ∧ d ≤ 216 ∧ d%5 ≠ 0 := by
  have checked : ∀ a ∈ choices u, 1 ≤ a ∧ a ≤ 216 ∧ a%5 ≠ 0 := by
    rcases g with rfl|rfl <;> decide +kernel
  exact checked d hd

/-- The first game has thirteen choices, the second twenty-four.
Here x measures a centre in units of five heaps. -/
theorem reverse (g : Star u v) (hn : 1 ≤ n) (h : Rare u n) :
    ∃ d x, d ∈ choices u ∧ value u v (5*x) = 0 ∧
      6*n ≤ d*x+(4-u+2*radius u-1) ∧ d*x+(4-u) ≤ 6*n+radius u := by
  have game : u = 1 ∨ u = 2 := by unfold Star at g; omega
  by_cases big : 5*radius u < origin u n
  · obtain ⟨y,lo,hi,modest,small⟩ := nearby g h big
    obtain ⟨i,j,m,t,z,eq,cost⟩ := minimum g (Or.inl modest : Safe u v y)
    have member := table (i := i) (j := j) game (by omega)
    let d := 2^i*3^j
    rw [← Nat.mul_assoc] at eq
    change d*m+t*5 = y at eq
    have unit : d%5 ≠ 0 := (choice_bounds game member).2.2
    have rem : (d%5*(m%5))%5 = 0 := by rw [← Nat.mul_mod]; omega
    have divide : m = 5*(m/5) := by
      rcases (by omega : d%5 = 1 ∨ d%5 = 2 ∨ d%5 = 3 ∨ d%5 = 4) with r|r|r|r <;>
        rw [r] at rem <;> omega
    refine ⟨d,m/5,member,by rwa [← divide],?_⟩
    have mul : d*m = 5*(d*(m/5)) := by
      conv => lhs; rw [divide]
      rw [Nat.mul_left_comm]
    have pos : 0 < 2^i*(3^j+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos (3^j))
    unfold origin at *
    omega
  have one : 1 ∈ choices u := by unfold choices; split <;> simp
  refine ⟨1,0,one,by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel,?_⟩
  unfold origin at big
  omega

theorem reverse14 (hn : 1 ≤ n) (h : Rare 1 n) :
    ∃ d x, d ∈ choices 1 ∧ value 1 4 (5*x) = 0 ∧
      6*n ≤ d*x+50 ∧ d*x ≤ 6*n+21 := by
  obtain ⟨d,x,hd,z,l,r⟩ := reverse (.inl ⟨rfl,rfl⟩ : Star 1 4) hn h
  exact ⟨d,x,hd,z,by simp [radius] at l r; omega⟩

theorem reverse23 (hn : 1 ≤ n) (h : Rare 2 n) :
    ∃ d x, d ∈ choices 2 ∧ value 2 3 (5*x) = 0 ∧
      6*n ≤ d*x+241 ∧ d*x ≤ 6*n+118 := by
  obtain ⟨d,x,hd,z,l,r⟩ := reverse (.inr ⟨rfl,rfl⟩ : Star 2 3) hn h
  exact ⟨d,x,hd,z,by simp [radius] at l r; omega⟩

end IMark.Long.ScaleChange
