import IMark.Research.ShortCountsSharp
import IMark.Research.Transfer14Balance
import IMark.Research.RayBalance

/-!
# Pointwise tests by changes in two low count bits

For n ≥ 1 the interval [5n−1, 15n−1) gains between one and six
losing heaps when n increases by one. In particular every slow
increase by less than four changes the count residue modulo four.
For the second game we use the existing test on full outgoing blocks.
-/

namespace IMark.Long.ShortCounts

open Rank Density

variable {u v n : Nat}

def shell (u v n : Nat) := count u v (5*n-1) (10*n)

theorem increments (g : Star u v) (hn : 1 ≤ n) :
    shell u v n < shell u v (n+1) ∧ shell u v (n+1) ≤ shell u v n+6 := by
  have lo := fifteen g (15*n-1)
  have cap (x : Nat) : count u v x 5 ≤ 2 := (window_info g x).1
  have hi : count u v (15*n-1) 15 ≤ 6 := by
    have h₁ := cap (15*n-1)
    have h₂ := cap (15*n-1+5)
    have h₃ := cap (15*n-1+5+5)
    unfold count at *
    change total (mark u v) (15*n-1) (5+(5+5)) ≤ 6
    rw [total_add,total_add _ _ 5 5]
    omega
  have h := cap (5*n-1)
  have z := total_add (mark u v) (5*n-1) (10*n) 15
  rw [show 10*n+15 = 5+10*(n+1) by omega,total_add _ _ 5 (10*(n+1)),
    show 5*n-1+10*n = 15*n-1 by omega,show 5*n-1+5 = 5*(n+1)-1 by omega] at z
  unfold shell
  unfold count at *
  omega

def Change (u v n : Nat) : Prop := shell u v n % 4 ≠ shell u v (n+1) % 4

theorem pointwise_iff_changes14 :
    Pointwise 1 4 ↔ ∀ B, ∃ n, B ≤ n ∧ Change 1 4 n := by
  constructor
  · intro pw B
    obtain ⟨n,hn,slow⟩ := Phase14.Balance.pointwise_iff_slow.mp pw (B+1)
    have inc := (increments (Or.inl ⟨rfl,rfl⟩ : Star 1 4) (n := n) (by omega)).1
    change shell 1 4 (n+1) < shell 1 4 n+4 at slow
    exact ⟨n,by omega,by unfold Change; omega⟩
  intro many
  apply Classical.byContradiction
  intro fail
  obtain ⟨r,b,_,steps⟩ := Phase14.Tail.exact_of_failure fail
  obtain ⟨n,hn,diff⟩ := many b
  have a := steps n hn
  have b := steps (n+1) (by omega)
  unfold Change shell at diff
  omega

theorem pointwise_iff_changes23 :
    Pointwise 2 3 ↔ ∀ B, ∃ n, B ≤ n ∧ 3 ≤ n%9 ∧
      RayBalance.hits n = 2 ∧ Change 2 3 n := by
  rw [RayBalance.pointwise_iff_full_slow]
  constructor
  · intro many B
    obtain ⟨n,hn,hr,full,slow⟩ := many (B+1)
    have inc := (increments (Or.inr ⟨rfl,rfl⟩ : Star 2 3) (n := n) (by omega)).1
    change shell 2 3 (n+1) < shell 2 3 n+4 at slow
    exact ⟨n,by omega,hr,full,by unfold Change; omega⟩
  intro many B
  obtain ⟨n,hn,hr,full,diff⟩ := many (B+1)
  refine ⟨n,by omega,hr,full,?_⟩
  have e := RayBalance.slide (n := n) (by omega)
  have a := RayBalance.cap (3*n)
  have b := RayBalance.cap (3*n+1)
  have c := RayBalance.cap (3*n+2)
  change RayBalance.zeros n % 4 ≠ RayBalance.zeros (n+1) % 4 at diff
  omega

end IMark.Long.ShortCounts
