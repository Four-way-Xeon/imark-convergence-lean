import IMark.Research.FlankHalf
import IMark.Research.Sparse
import IMark.Research.Density

/-!
# Two specified residues in every interval

The opening is covered by one 96-bit calculation. All interval counts
below include starts at the origin, in both starred games.
-/

namespace IMark.Long.FlankCounts

open Density Tracks

variable {u v c A B L : Nat} {f : Nat → Nat}

private theorem opening (ha : A < 77) (r : Nat) :
    ∃ x, A ≤ x ∧ x ≤ A+72 ∧ flank 1 x r ∧ value 2 3 x = 0 := by
  have ok := Sparse.base_sound (u := 2) (v := 3) (n := 96) (x := 0xc31886230c606318c6230863)
    (by decide) (by decide) (by decide +kernel)
  have hit : ∀ i : Fin 77, ∀ j : Fin 5, ∃ x : Fin 96, i.val ≤ x.val ∧
      x.val ≤ i.val+72 ∧ flank 1 x.val j.val ∧ (0xc31886230c606318c6230863 : Nat).testBit x.val = true := by
    unfold flank
    decide +kernel
  obtain ⟨x,l,t,h,z⟩ := hit ⟨A,ha⟩ ⟨r%5,by omega⟩
  change flank 1 x.val (r%5) at h
  refine ⟨x,l,t,by unfold flank at *; omega,?_⟩
  simpa using (ok x.val x.isLt).mp z

theorem pair23 (hc : PaperBound 2 3 c) (hw : A+c+72 ≤ B) (r : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ flank 1 x r ∧ value 2 3 x = 0 := by
  by_cases ha : A < 77
  · obtain ⟨x,l,t,h,z⟩ := opening ha r
    exact ⟨x,l,by omega,h,z⟩
  exact FlankGap.pair23 hc (by omega) r

def overhead (u : Nat) := if u = 1 then 256 else 72

theorem pair (g : Row u v) (hc : PaperBound u v c)
    (hw : A+c+overhead u ≤ B) (r : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ flank (3-u) x r ∧ value u v x = 0 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact FlankHalf.pair14 hc hw r
  exact pair23 hc hw r

/-- The zeros in the interval use at least three residues. -/
theorem outside_two (g : Row u v) (hc : PaperBound u v c)
    (hw : A+c+overhead u ≤ B) (a b : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ x%5 ≠ a%5 ∧ x%5 ≠ b%5 ∧ value u v x = 0 := by
  have choose : ∀ i j : Fin 5, ∃ r : Fin 5,
      ¬ flank (3-u) i r ∧ ¬ flank (3-u) j r := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold flank <;> decide +kernel
  obtain ⟨r,ha,hb⟩ := choose ⟨a%5,by omega⟩ ⟨b%5,by omega⟩
  change ¬ flank (3-u) (a%5) r.val at ha
  change ¬ flank (3-u) (b%5) r.val at hb
  obtain ⟨x,l,t,h,z⟩ := pair g hc hw r
  refine ⟨x,l,t,?_,?_,z⟩ <;> unfold flank at * <;> omega

/-- Count disjoint hits, with no divisibility hypothesis on the
length of the interval. -/
theorem blocks (one : ∀ a, ∃ x, a ≤ x ∧ x < a+L ∧ f x = 1) (A N : Nat) :
    N/L ≤ total f A N := by
  have get (m : Nat) : 1 ≤ total f m L := by
    obtain ⟨x,l,r,h⟩ := one m
    have e := total_add f m (x-m) (L-(x-m)-1+1)
    rw [show x-m+(L-(x-m)-1+1) = L by omega,Nat.add_sub_of_le l,total,h] at e
    omega
  have many (k : Nat) : k ≤ total f A (L*k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Nat.mul_succ,total_add]
      exact Nat.add_le_add ih (get _)
  have cut := total_add f A (L*(N/L)) (N%L)
  rw [Nat.div_add_mod] at cut
  exact Nat.le_trans (many (N/L)) (by rw [cut]; omega)

def inside (u v r x : Nat) :=
  if (x+(3-u))%5 = r%5 ∨ (r+(3-u))%5 = x%5 then mark u v x else 0

def outside (u v a b x : Nat) :=
  if x%5 = a%5 ∨ x%5 = b%5 then 0 else mark u v x

theorem pair_count (g : Row u v) (hc : PaperBound u v c) (A N r : Nat) :
    N/(c+overhead u+1) ≤ total (inside u v r) A N := by
  apply blocks
  intro a
  obtain ⟨x,l,t,h,z⟩ := pair g hc (A := a) (B := a+c+overhead u) (by omega) r
  refine ⟨x,l,by omega,?_⟩
  unfold inside
  rw [ite_eq_left (by unfold flank at h; omega),mark_iff]
  exact z

theorem outside_count (g : Row u v) (hc : PaperBound u v c) (A N a b : Nat) :
    N/(c+overhead u+1) ≤ total (outside u v a b) A N := by
  apply blocks
  intro x
  obtain ⟨m,l,t,h,i,z⟩ := outside_two g hc (A := x) (B := x+c+overhead u) (by omega) a b
  refine ⟨m,l,by omega,?_⟩
  unfold outside
  rw [ite_eq_right (by omega),mark_iff]
  exact z

end IMark.Long.FlankCounts
