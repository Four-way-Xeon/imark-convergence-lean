import IMark.Research.RayExitLabel

/-!
# Compatibility with the existing catalogue

Removing the first two powers of three changes the comparison on
a possible finite prefix. It does not change the primitive labels.
-/

namespace IMark.Long.Rank.Phase14.Exit

open Tail SparseWaves.RayCode14

variable {P : Nat} {S : Nat → Prop}

theorem identify (p : Represents S (value 1 4)) : S = Primitive := by
  obtain ⟨⟨m,h⟩,a,agree⟩ := p
  funext r
  apply propext
  by_cases d : 3 ∣ r
  · exact iff_of_false (fun e => h.primitive r e d) (fun e => e.2 d)
  have read (j : Nat) (lo : a+2 ≤ j) : Tail.event (3^(j+2)*r) ↔ S r := by
    have scale : 5*(3^(j+2)*r)=3^j*(45*r) := by
      rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm 5 (3^j),←Nat.mul_assoc 5]
    have big : a ≤ 3^j*(45*r)-2 := by
      have := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
      have := Nat.le_mul_of_pos_right (3^j) (by omega : 0 < 45*r)
      omega
    unfold Tail.event
    rw [scale]
    exact (agree _ big).trans (h.read d j)
  constructor
  · intro hr
    refine ⟨⟨h.odd _ hr,a+4,?_⟩,d⟩
    intro j hj
    have e := (read (j-2) (by omega)).mpr hr
    rwa [show j-2+2=j by omega] at e
  rintro ⟨⟨_,b,all⟩,_⟩
  exact (read (a+b+2) (by omega)).mp (all _ (by omega))

theorem Clear.represents (h : Clear P) : Represents Primitive (value 1 4) := by
  obtain ⟨S,p,_⟩ := actual_iff.mp h.failure
  rwa [identify p] at p

end IMark.Long.Rank.Phase14.Exit
