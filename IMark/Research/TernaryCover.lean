import IMark.Research.PebbleScaleDefs
import IMark.Research.TernaryStars

/-!
# A finite cover up to ternary scaling excludes an interval

The coordinates of the cover may depend on the cutoff Y. We choose a
finite list of separated visits first, and only then invoke the cover
with a large enough cutoff to include those visits simultaneously.
-/

namespace IMark.Long.PebbleScale

open IMark.Ternary

variable {P Q : Nat → Prop} {A B E K d i j m y k : Nat}

/-- An interval and all its ternary dilates, with room on either side
for errors measured in the units of the original point. -/
private def Window (d A i y : Nat) : Prop :=
  ∃ k, (d*(A+4*i+1))*3^k ≤ y ∧ y ≤ (d*(A+4*i+4))*3^k

private theorem apart (hd : 0 < d) (hA : 4*K+8 ≤ A) (ij : i < j) (jj : j ≤ K)
    (x : Window d A i y) (z : Window d A j y) : False := by
  obtain ⟨p,px,px'⟩ := x
  obtain ⟨q,qz,qz'⟩ := z
  by_cases pq : p ≤ q
  · have lt := Nat.mul_lt_mul_of_pos_left (show A+4*i+4 < A+4*j+1 by omega) hd
    have f := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := p) (by decide : 0 < 3))
    have g := Nat.mul_le_mul_left (d*(A+4*j+1)) (Nat.pow_le_pow_right (by decide : 0 < 3) pq)
    omega
  · have lt := Nat.mul_lt_mul_of_pos_left (show A+4*j+4 < (A+4*i+1)*3 by omega) hd
    have f := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := q) (by decide : 0 < 3))
    rw [← Nat.mul_assoc d, Nat.mul_assoc _ 3, Nat.mul_comm 3 (3^q), ← Nat.pow_succ] at f
    have g := Nat.mul_le_mul_left (d*(A+4*i+1))
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show q+1 ≤ p by omega))
    exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le f g)) (Nat.le_trans px qz')

private theorem padded (hd : 0 < d)
    (hl : (A+4*i+2)*3^k ≤ m) (hr : m ≤ (A+4*i+3)*3^k) (he : E ≤ 3^k)
    (lo : 3^j*(d*m) ≤ y+E*3^j) (hi : y ≤ 3^j*(d*m)+E*3^j) :
    Window d A i y := by
  have pad := Nat.le_trans he (Nat.le_mul_of_pos_left (3^k) hd)
  have left : d*((A+4*i+1)*3^k)+E ≤ d*m := by
    have a := Nat.mul_le_mul_left d hl
    rw [show A+4*i+2 = (A+4*i+1)+1 by omega, Nat.succ_mul, Nat.mul_add] at a
    omega
  have right : d*m+E ≤ d*((A+4*i+4)*3^k) := by
    have a := Nat.mul_le_mul_left d hr
    rw [show A+4*i+4 = (A+4*i+3)+1 by omega, Nat.succ_mul, Nat.mul_add]
    omega
  have fl := Nat.mul_le_mul_right (3^j) left
  have fr := Nat.mul_le_mul_right (3^j) right
  rw [Nat.add_mul, Nat.mul_comm (d*m)] at fl fr
  refine ⟨k+j,?_,?_⟩
  · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc d]
    omega
  · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc d]
    omega

/-- Finite simultaneous selection, without a bound on return times. -/
private theorem bounded_selection {S : Nat → Nat → Prop}
    (pick : ∀ i, i ≤ K → ∃ m, S i m) : ∃ Y, ∀ i, i ≤ K → ∃ m, m ≤ Y ∧ S i m := by
  induction K with
  | zero =>
    obtain ⟨x,h⟩ := pick 0 (by omega)
    exact ⟨x,fun i hi => ⟨x,Nat.le_refl _,by rwa [show i = 0 by omega]⟩⟩
  | succ K ih =>
    obtain ⟨Y,hY⟩ := ih (fun i hi => pick i (by omega))
    obtain ⟨x,hx⟩ := pick (K+1) (by omega)
    refine ⟨max x Y,?_⟩
    intro i hi
    by_cases e : i ≤ K
    · obtain ⟨m,hm,h⟩ := hY i e
      exact ⟨m,by omega,h⟩
    exact ⟨x,by omega,by rwa [show i = K+1 by omega]⟩

private theorem uncovered (coord : Nat → Nat) (hd : 0 < d) (hA : 4*K+8 ≤ A)
    (h : ∀ i, i ≤ K → ∃ j, j < K ∧ Window d A i (coord j)) : False := by
  have choose (i : Nat) : ∃ j, i ≤ K → j < K ∧ Window d A i (coord j) := by
    by_cases e : i ≤ K
    · obtain ⟨j,hj⟩ := h i e
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun hi => (e hi).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp choose
  let L := (List.range (K+1)).map f
  have nodup : L.Nodup := by
    unfold L
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    intro eq
    have w := (hf i (by omega)).2
    rw [eq] at w
    exact apart hd hA ij (by omega) w (hf j (by omega)).2
  have sub : L ⊆ List.range K := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hi
    exact List.mem_range.mpr (hf i (by omega)).1
  have := nodup.length_le_of_subset sub
  simp only [L,List.length_map,List.length_range] at this
  omega

/-- The covered points may be a fixed dilation of the set of interest. -/
theorem ForwardCover.nd (c : ForwardCover P) (hd : 0 < d)
    (scaled : ∀ m, Q m → P (d*m)) : ND Q := by
  apply Classical.byContradiction
  intro h
  obtain ⟨a,b,ha,hb,hit⟩ := interior_iff.mpr h
  obtain ⟨K,E,B,c⟩ := c
  let r := 4*K+8
  let A := a*3^r
  have big : 4*K+8 < 3^r := Nat.lt_pow_self (by decide)
  have size : 4*K+8 ≤ A := Nat.le_trans (Nat.le_of_lt big) (Nat.le_mul_of_pos_left _ ha)
  have wide : A+3^r ≤ b*3^r := by
    have := Nat.mul_le_mul_right (3^r) hb
    rwa [Nat.succ_mul] at this
  let S (i m : Nat) := Q m ∧ B ≤ d*m ∧
    ∃ k : Nat, (A+4*i+2)*3^k ≤ m ∧ m ≤ (A+4*i+3)*3^k ∧ E ≤ 3^k
  have pick (i : Nat) (hi : i ≤ K) : ∃ m, S i m := by
    obtain ⟨k,hk,m,lo,up,pm⟩ := hit r (A+4*i+2) (A+4*i+3)
      (by change A < _; omega) (by omega) (by omega) (B+E)
    have large := Nat.lt_pow_self (a := 3) (n := k) (by decide)
    have m₀ := Nat.le_mul_of_pos_left (3^k) (by omega : 0 < A+4*i+2)
    have dm := Nat.le_mul_of_pos_left m hd
    exact ⟨m,pm,by omega,k,lo,up,by omega⟩
  obtain ⟨Y,samples⟩ := bounded_selection pick
  obtain ⟨coord,f⟩ := c (B+d*Y) (by omega)
  apply uncovered coord hd size
  intro i hi
  obtain ⟨m,sm,pm,bm,k,lo,up,he⟩ := samples i hi
  have := Nat.mul_le_mul_left d sm
  obtain ⟨j,p,hj,hl,hr⟩ := f (d*m) bm (by omega) (scaled m pm)
  exact ⟨j,hj,padded hd lo up he hl hr⟩

theorem ForwardCover.finite_centers {u v : Nat} (g : Rank.Star u v)
    (c : ForwardCover P) (scaled : ∀ m, value u v (5*m) = 0 → P (5*m)) :
    ∃ N, ∀ n, N ≤ n → value u v (5*n) ≠ 0 :=
  (Stars.finite_iff_nd g).mpr (c.nd (by decide : 0 < 5) scaled)

end IMark.Long.PebbleScale
