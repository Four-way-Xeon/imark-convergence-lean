import IMark.Research.ThirdResidues

/-!
# A polynomial bound on the exceptional even heaps

Let r be the residue modulo w = u+v and d = v-u. For heaps equal
to two modulo four, the half has a losing subtraction follower at
residue (r+d)/2 or (r-d)/2. A residue below d can only move up
toward d, and a residue above d moves down or changes sides. The
residue d itself is impossible. The weight below pays for a factor
of two in heap size on each such move. A fork instead lowers the
residue by d and only costs an additive 2v.
-/

namespace IMark.Long.ThirdResidues

open Tracks

variable {u v n m r s d : Nat}

def weight (d r : Nat) := if r < d then d-r else 2*d*(r-d)

theorem off (g : Same u v) (h : Hit u v n) : n%(u+v) ≠ v-u := by
  have du := g.left
  have dv := g.right
  have w : 3 ∣ u+v := by omega
  have unit : ¬3 ∣ n%(u+v) := fun e => h.1 ((Nat.dvd_mod_iff w).mp e)
  omega

private theorem lower (pos : 0 < d) (neq : r ≠ d) : 1 ≤ weight d r := by
  unfold weight
  split
  · omega
  exact Nat.mul_pos (by omega) (by omega)

private theorem fork_weight (pos : 0 < d) (neq : r ≠ d) (e : s+d = r) :
    weight d s < weight d r := by
  unfold weight
  rw [ite_eq_right (show ¬r < d by omega)]
  split
  · next lt =>
    have := Nat.le_mul_of_pos_right (2*d) (show 0 < r-d by omega)
    omega
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

private theorem half_weight (pos : 0 < d) (neq : r ≠ d)
    (e : 2*s = r+d ∨ 2*s+d = r) : 2*weight d s ≤ weight d r := by
  unfold weight
  by_cases small : r < d
  · rw [ite_eq_left small,ite_eq_left (show s < d by omega)]
    omega
  rw [ite_eq_right small]
  split
  · have := Nat.le_mul_of_pos_right (2*d) (show 0 < r-d by omega)
    omega
  rw [Nat.mul_left_comm 2 (2*d)]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem descends (g : Same u v) (h : Hit u v n) (four : ¬4 ∣ n) :
    ∃ q, q < n ∧ Hit u v q ∧ n ≤ 2*q+2*v ∧
      2*weight (v-u) (q%(u+v)) ≤ weight (v-u) (n%(u+v)) := by
  have hu := g.pos
  have hv := g.lt
  have two := h.2.1
  have a := (support g h).1
  rcases half g h four with ⟨l,p⟩|⟨l,p⟩
  · let q := n/2-u
    have b : q%(u+v) < u := (support g p).1
    refine ⟨q,by unfold q; omega,p,by unfold q; omega,half_weight (by omega) (off g h) (.inl ?_)⟩
    calc 2*(q%(u+v))
      _ = (2*(q%(u+v)))%(u+v) := (Nat.mod_eq_of_lt (by omega)).symm
      _ = (n+(v-u))%(u+v) := by
        rw [Nat.mul_mod_mod,show n+(v-u)=2*q+(u+v) by unfold q; omega,Nat.add_mod_right]
      _ = n%(u+v)+(v-u) := by rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega)]
  let q := n/2-v
  have b : q%(u+v) < u := (support g p).1
  refine ⟨q,by unfold q; omega,p,by unfold q; omega,half_weight (by omega) (off g h) (.inr ?_)⟩
  calc 2*(q%(u+v))+(v-u)
    _ = (2*(q%(u+v))+(v-u))%(u+v) := (Nat.mod_eq_of_lt (by omega)).symm
    _ = (2*q+(v-u))%(u+v) := by
      rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
    _ = n%(u+v) := by rw [show n = 2*q+(v-u)+(u+v) by unfold q; omega,Nat.add_mod_right]

theorem estimate (g : Same u v) (h : Hit u v n) :
    n+4*v ≤ 5*v*weight (v-u) (n%(u+v)) := by
  have hu := g.pos
  have hv := g.lt
  have ou := g.odd
  have ov := g.equal
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have reduce (m : Nat) (le : m ≤ n) (gap : n ≤ m+(u+v)) (hm : Hit u v m)
        (e : m%(u+v) = n%(u+v)) (four : ¬4 ∣ m) :
        n+4*v ≤ 5*v*weight (v-u) (n%(u+v)) := by
      obtain ⟨q,l,p,sz,w⟩ := descends g hm four
      have old := ih q (by omega) p
      rw [e] at w
      have cost := Nat.mul_le_mul_left (5*v) w
      rw [Nat.mul_left_comm (5*v) 2] at cost
      omega
    by_cases small : n < u+v
    · have lt := (support g h).1
      rw [Nat.mod_eq_of_lt small] at lt
      have := Nat.mul_le_mul_left (5*v) (lower (by omega) (off g h))
      omega
    by_cases four : 4 ∣ n
    · rcases fork g h (by omega) with old|⟨l,p,q⟩
      · exact reduce (n-(u+v)) (by omega) (by omega) old
          (Nat.mod_eq_sub_mod (by omega : u+v ≤ n)).symm (by omega)
      have w := fork_weight (by omega) (off g h)
        (midpoint g l (support g p) (support g q)).2
      have prior := ih _ (by omega) q
      have cost := Nat.mul_le_mul_left (5*v) w
      rw [Nat.mul_succ] at cost
      omega
    exact reduce n (Nat.le_refl _) (by omega) h rfl four

def cutoff (u v : Nat) := 5*v*(2*(v-u)*u)

theorem bounded (g : Same u v) (h : Hit u v n) : n+4*v ≤ cutoff u v := by
  have hu := g.pos
  have hv := g.lt
  have a := (support g h).1
  apply Nat.le_trans (estimate g h)
  apply Nat.mul_le_mul_left
  unfold weight
  split
  · have := Nat.le_mul_of_pos_right (2*(v-u)) hu
    omega
  exact Nat.mul_le_mul_left _ (by omega)

theorem parity (g : Same u v) (late : cutoff u v ≤ n) (unit : ¬3 ∣ n) :
    value u v n = 0 ↔ ¬2 ∣ n := by
  have ⟨hu,hv,ou,ov,du,dv⟩ := g
  have big : 5*v ≤ cutoff u v :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hu)
  constructor
  · intro z e
    have := bounded g (n := n) ⟨unit,e,z⟩
    omega
  intro odd
  apply (real_zero_iff hu hv (by omega)).mpr
  refine ⟨fun z => ?_,fun z => ?_,fun gate => by have := gate_dvd gate; omega⟩
  · have := bounded g (n := n-v) ⟨by omega,by omega,z⟩
    omega
  have := bounded g (n := n-u) ⟨by omega,by omega,z⟩
  omega

end IMark.Long.ThirdResidues
