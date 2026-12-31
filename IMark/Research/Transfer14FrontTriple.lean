import IMark.Research.Transfer14FrontTripleBook14
import IMark.Research.Transfer14FrontTripleBook23
import IMark.Research.Transfer14FrontTripleModel
import IMark.Research.TernaryStars

/-!
# Three consecutive centre hits characterize pointwise convergence

In the first game each sufficiently late centre hit forces a nearby
triple on one of 25 quotient rows. In the second, the other possibility
is inheritance from the ceiling of the third, with a nonzero remainder.
If the latter held at all sufficiently late hits, the ternary expansion
of n−1 would have to avoid the digit 2 after every sufficiently late
prefix. The ternary interior theorem rules out that alternative.
-/

namespace IMark.Long.Train

open Rank TripleTest IMark.Ternary

variable {u v n : Nat}

theorem cluster14 (hn : 15552 ≤ n) (hp : value 1 4 (5*n) = 0) : Cluster 1 4 n := by
  apply Classical.byContradiction
  intro h
  let x : Witness := ⟨1,4,n,by decide,by decide,by decide,hn,hp,h,by omega⟩
  exact TripleTest.Game14.impossible x.models

theorem cluster_or_third (g : Star u v) (hn : 15552 ≤ n) (hp : value u v (5*n) = 0) :
    Cluster u v n ∨ (n%3 ≠ 0 ∧ value u v (5*((n+2)/3)) = 0) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (cluster14 hn hp)
  by_cases h : Cluster 2 3 n
  · exact .inl h
  apply Or.inr
  apply Classical.byContradiction
  intro no
  have bad : n%3 = 0 ∨ value 2 3 (5*(n/3+1)) ≠ 0 := by
    by_cases hz : n%3 = 0
    · exact .inl hz
    exact .inr (fun he => no ⟨hz,by rwa [show (n+2)/3 = n/3+1 by omega]⟩)
  let x : Witness := ⟨2,3,n,by decide,by decide,by decide,hn,hp,h,fun _ => bad⟩
  exact TripleTest.Game23.impossible x.models

/-- A forbidden last digit propagates through the entire cell
((j-1)·3^k, j·3^k] when j is a sufficiently large multiple of three. -/
theorem forbidden_cell {P : Nat → Prop} {N j : Nat}
    (h : ∀ m, N ≤ m → P m → m%3 ≠ 0 ∧ P ((m+2)/3))
    (hj : N < j) (hd : j%3 = 0) (k m : Nat) (hl : (j-1)*3^k < m) (hr : m ≤ j*3^k) :
    ¬ P m := by
  have high : N ≤ m := by
    have := Nat.le_mul_of_pos_right (j-1) (Nat.pow_pos (n := k) (by decide : 0 < 3))
    omega
  induction k generalizing m with
  | zero =>
    have he : m = j := by simp only [Nat.pow_zero,Nat.mul_one] at hl hr; omega
    intro hm
    exact (h m high hm).1 (he.symm ▸ hd)
  | succ k ih =>
    intro hm
    have hq := (h m high hm).2
    rw [Nat.pow_succ,← Nat.mul_assoc] at hl hr
    have := Nat.le_mul_of_pos_right (j-1) (Nat.pow_pos (n := k) (by decide : 0 < 3))
    apply ih ((m+2)/3) <;> first | exact hq | omega

/-- An interior interval is incompatible with eventual inheritance
from the ceiling of the third with a nonzero remainder. -/
theorem stops {P : Nat → Prop} (inside : Interior P) (N : Nat) :
    ∃ n, N ≤ n ∧ P n ∧ ¬ (n%3 ≠ 0 ∧ P ((n+2)/3)) := by
  apply Classical.byContradiction
  intro none
  have inherit' (m : Nat) (hm : N ≤ m) (p : P m) : m%3 ≠ 0 ∧ P ((m+2)/3) :=
    Classical.byContradiction (fun h => none ⟨m,hm,p,h⟩)
  obtain ⟨a,b,ha,hb,visit⟩ := inside
  let i := a*3^N
  have pow : N < 3^N := Nat.lt_pow_self (by decide)
  have high : N < i := Nat.lt_of_lt_of_le pow (Nat.le_mul_of_pos_left _ ha)
  have room : i < b*3^N := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))
  obtain ⟨k,_,m,ml,mh,p⟩ := visit (N+2) (9*i+7) (9*i+8)
    (by rw [Nat.pow_add,← Nat.mul_assoc]; unfold i; omega) (by omega)
    (by rw [Nat.pow_add,← Nat.mul_assoc b]; omega) 0
  have big : 0 < 3^k := Nat.pow_pos (by decide)
  apply forbidden_cell inherit' (j := 3*i+3) (by omega) (by omega) (k+1) m _ _ p
  · rw [Nat.pow_succ,← Nat.mul_assoc, show 3*i+3-1 = 3*i+2 by omega,Nat.add_mul,
      Nat.mul_assoc]
    rw [Nat.add_mul,Nat.mul_assoc] at ml
    omega
  · rw [Nat.pow_succ,← Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc]
    rw [Nat.add_mul,Nat.mul_assoc] at mh
    omega

theorem pointwise_iff_triple (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N ≤ m ∧ Triple u v m := by
  constructor
  · intro h N
    obtain ⟨n,hn,hp,stop⟩ := stops ((Stars.pointwise_iff_interior g).mp h) (1296*(N+12))
    obtain ⟨r,m,hr,hm,_,tr⟩ := (cluster_or_third g (n := n) (by omega) hp).resolve_right stop
    have tab : ∀ i : Fin 25, scale i.val ≤ 1296 := by decide +kernel
    have hs : scale r ≤ 1296 := tab ⟨r,hr⟩
    have hd : 0 < scale r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have lo : N+12 ≤ n/scale r := (Nat.le_div_iff_mul_le hd).mpr
      (Nat.le_trans (Nat.mul_le_mul_left _ hs) (by omega))
    exact ⟨m,by omega,tr⟩
  · intro h
    apply (Stars.pointwise_iff_five g).mpr
    intro N
    obtain ⟨m,hm,tp⟩ := h N
    exact ⟨5*m,by omega,Nat.dvd_mul_right _ _,tp.1.1⟩

end IMark.Long.Train
