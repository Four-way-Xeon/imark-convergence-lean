import IMark.Research.Tracks

/-!
# Counting witnesses on disjoint squares of parameters

Put the smaller step in block i and the larger in block j, i < j.
Whole blocks are enough for a lower bound. The lemma on rational
proportions uses only inequalities between natural numbers.
-/

namespace IMark.Long.ParameterTiles

abbrev Pairs := List (Nat × Nat)

structure Tile (P : Nat → Nat → Prop) (m size : Nat) where
  block : Nat → Nat → Pairs
  length : ∀ i j, (block i j).length = size
  distinct : ∀ i j, (block i j).Nodup
  valid : ∀ i j, i < j → ∀ p ∈ block i j,
    m*i < p.1 ∧ p.1 ≤ m*(i+1) ∧ m*j < p.2 ∧ p.2 ≤ m*(j+1) ∧ P p.1 p.2

variable {P : Nat → Nat → Prop} {m size i j n : Nat}

namespace Tile

variable (T : Tile P m size)

def strip (j : Nat) : Nat → Pairs
  | 0 => []
  | i+1 => strip j i ++ T.block i j

def triangle : Nat → Pairs
  | 0 => []
  | j+1 => triangle j ++ T.strip j j

theorem strip_length (i j : Nat) : (T.strip j i).length = size*i := by
  induction i with
  | zero => simp [strip]
  | succ i ih => rw [strip,List.length_append,ih,T.length,Nat.mul_succ]

theorem strip_valid (h : i ≤ j) (p : Nat × Nat) (hp : p ∈ T.strip j i) :
    0 < p.1 ∧ p.1 ≤ m*i ∧ m*j < p.2 ∧ p.2 ≤ m*(j+1) ∧ P p.1 p.2 := by
  induction i with
  | zero => simp [strip] at hp
  | succ i ih =>
    rw [strip,List.mem_append] at hp
    rcases hp with old|fresh
    · obtain ⟨lo,hi,rest⟩ := ih (by omega) old
      exact ⟨lo,Nat.le_trans hi (Nat.mul_le_mul_left _ (by omega)),rest⟩
    obtain ⟨lo,rest⟩ := T.valid i j h p fresh
    exact ⟨by omega,rest⟩

theorem strip_distinct (h : i ≤ j) : (T.strip j i).Nodup := by
  induction i with
  | zero => simp [strip]
  | succ i ih =>
    rw [strip,List.nodup_append]
    refine ⟨ih (by omega),T.distinct _ _,?_⟩
    intro p hp q hq eq
    subst q
    exact Nat.not_lt_of_ge (T.strip_valid (i := i) (j := j) (by omega) p hp).2.1 (T.valid _ _ h p hq).1

theorem triangle_length (n : Nat) :
    2*(T.triangle n).length = size*(n*(n-1)) := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    have eq : (n+1)*n = n*(n-1)+2*n := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.succ_mul (n+1),Nat.add_sub_cancel,Nat.mul_succ (n+1) n]
        omega
    rw [triangle,List.length_append,T.strip_length,Nat.mul_add,ih,Nat.add_sub_cancel,eq,
      Nat.mul_add size,Nat.mul_left_comm size 2]

theorem triangle_valid (p : Nat × Nat) (hp : p ∈ T.triangle n) :
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ m*n ∧ P p.1 p.2 := by
  induction n with
  | zero => simp [triangle] at hp
  | succ n ih =>
    rw [triangle,List.mem_append] at hp
    rcases hp with old|fresh
    · obtain ⟨a,b,c,d⟩ := ih old
      exact ⟨a,b,Nat.le_trans c (Nat.mul_le_mul_left _ (by omega)),d⟩
    obtain ⟨a,b,c,d⟩ := T.strip_valid (Nat.le_refl _) p fresh
    exact ⟨a,by omega,d⟩

theorem triangle_distinct (n : Nat) : (T.triangle n).Nodup := by
  induction n with
  | zero => simp [triangle]
  | succ j ih =>
    rw [triangle,List.nodup_append]
    refine ⟨ih,T.strip_distinct (Nat.le_refl _),?_⟩
    intro p hp q hq eq
    subst q
    exact Nat.not_lt_of_ge (T.triangle_valid p hp).2.2.1
      (T.strip_valid (Nat.le_refl _) p hq).2.2.1

end Tile

/-- Every fraction a/b below the claimed lower proportion is achieved
from some explicit N on, using pairwise distinct witnesses only. -/
def Lower (P : Nat → Nat → Prop) (a b : Nat) : Prop :=
  ∀ r s : Nat, r*b < s*a → ∃ M : Nat, ∀ N : Nat, M ≤ N →
    ∃ ps : Pairs, ps.Nodup ∧ r*((N-1)*(N-2)) < s*(2*ps.length) ∧
      ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧ P p.1 p.2

private theorem round {A B k : Nat} (lt : A < B) (large : 4*A+2 ≤ k) :
    A*((k+1)*(k+1)) < B*(k*(k-1)) := by
  have e : (k+1)*(k+1) = k*(k-1)+(3*k+1) := by
    have aux : k*(k-1)+k = k*k := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ k by omega)]
    rw [Nat.succ_mul k,Nat.mul_succ k];omega
  have c := Nat.mul_le_mul_right k (show 4*A+1 ≤ k-1 by omega)
  rw [Nat.succ_mul, Nat.mul_assoc, Nat.mul_comm (k-1)] at c
  have enough : A*(3*k+1) < k*(k-1) := by
    rw [Nat.mul_add,Nat.mul_left_comm A 3,Nat.mul_one]
    omega
  have h := Nat.mul_le_mul_right (k*(k-1)) lt
  rw [Nat.succ_mul] at h
  rw [e,Nat.mul_add]
  omega

theorem lower_of_count (hm : 0 < m) {a b : Nat}
    (ratio : ∀ r s : Nat, r*b < s*a → r*(m*m) < s*size)
    (supply : ∀ k : Nat, ∃ ps : Pairs, ps.Nodup ∧ size*(k*(k-1)) ≤ 2*ps.length ∧
      ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ m*k ∧ P p.1 p.2) : Lower P a b := by
  intro r s lt
  refine ⟨m*(4*(r*(m*m))+2)+1,?_⟩
  intro N hn
  let k := (N-1)/m
  have high : 4*(r*(m*m))+2 ≤ k := by
    rw [show k = (N-1)/m by rfl,Nat.le_div_iff_mul_le hm,Nat.mul_comm];omega
  have lo : m*k ≤ N-1 := Nat.mul_div_le _ _
  have top : N-1 ≤ m*(k+1) := by
    have le := Nat.div_add_mod (N-1) m
    have rem := Nat.mod_lt (N-1) hm
    unfold k
    rw [Nat.mul_succ]
    omega
  obtain ⟨ps,no,sz,all⟩ := supply k
  refine ⟨ps,no,?_,?_⟩
  · have t := Nat.mul_le_mul_left r (Nat.mul_le_mul top (Nat.le_trans
        (by omega : N-2 ≤ N-1) top))
    have w := round (ratio _ _ lt) high
    apply Nat.lt_of_le_of_lt t
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left s sz)
    rw [show r*(m*(k+1)*(m*(k+1))) = r*(m*m)*((k+1)*(k+1)) by ac_rfl,
      ← Nat.mul_assoc s]
    exact w
  intro p hp
  obtain ⟨i,j,l,a⟩ := all p hp
  exact ⟨i,j,by omega,a⟩

theorem Tile.lower (T : Tile P m size) (hm : 0 < m) {a b : Nat}
    (ratio : ∀ r s : Nat, r*b < s*a → r*(m*m) < s*size) : Lower P a b := by
  apply lower_of_count hm ratio
  intro k
  exact ⟨T.triangle k,T.triangle_distinct k,Nat.le_of_eq (T.triangle_length k).symm,
    fun p hp => T.triangle_valid p hp⟩

end IMark.Long.ParameterTiles
