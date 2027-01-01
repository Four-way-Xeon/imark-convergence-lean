import IMark.Research.RayClass14
import IMark.Research.Transfer14Tail
import IMark.Research.FiveTest

/-!
# Consequences for the unmodified first game

The conditional starting index for the earlier ray law is linear in
the last permitted zero centre. The catalogue of any eventual
exceptional regime is nonempty by Later14.interval.
-/

namespace IMark.Long.SparseWaves.RayCode14

open Rank

variable {S : Nat → Prop} {N : Nat}

theorem actual_tail (N : Nat)
    (p : ∀ x, N ≤ x → 5 ∣ x → value 1 4 x ≠ 0) :
    Tail (fun x => value 1 4 x = 0) (N+200) := by
  refine ⟨by omega,?_,?_⟩
  · intro x hx
    exact updated (by omega) (value_eq 1 4 x)
  · exact fun x hx => p x (by omega)

/-- A linear starting index for all seven fields of the earlier law.
The index n here names the block with centre 5*n. -/
theorem actual_law (N : Nat)
    (p : ∀ x, N ≤ x → 5 ∣ x → value 1 4 x ≠ 0) :
    Phase14.Tail.Law (7800 * (N+200)) := by
  have h := actual_tail N p
  refine ⟨by omega,fun _ _ => p _ (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · exact fun n hn => h.no_mirror (n := n) (by omega)
  · exact fun n hn => h.odd (n := n) (by omega)
  · exact fun _ hn => h.triple hn
  · exact fun _ hn => h.left hn
  · exact fun n hn => h.right (n := n) (Nat.le_trans (Nat.mul_le_mul_right _
      (by decide : 2000 ≤ 7800)) hn)

theorem actual_nonempty (p : Represents S (value 1 4)) : ∃ r, S r := by
  obtain ⟨b,o⟩ := p.off
  obtain ⟨_,a,w⟩ := p
  obtain ⟨x,hx,_,z,d⟩ := Later14.interval (N := a+b+73) (by omega)
  rcases d with d | d
  · exact False.elim (o _ (by omega) d z)
  have e := (w _ (by omega)).mp z
  simp [Four.hit,show x%5=3 by omega] at e
  obtain ⟨r,u,_⟩ := e
  exact ⟨r,u⟩

/-- Failure of pointwise convergence for the actual game is equivalent
to a unique nonempty catalogue. This does not assert that one exists. -/
theorem actual_iff :
    ¬ Pointwise 1 4 ↔ ∃ S, Represents S (value 1 4) ∧ (∃ r, S r) ∧
      ∀ T, Represents T (value 1 4) → S = T := by
  rw [Stars.pointwise_iff_five (Or.inl ⟨rfl,rfl⟩)]
  constructor
  · intro fail
    have off : Off (value 1 4) := by
      apply Classical.byContradiction
      intro no
      apply fail
      intro b
      apply Classical.byContradiction
      exact fun e => no ⟨b,fun n hn d z => e ⟨n,hn,d,z⟩⟩
    have rule : SelfTail 1 4 0 (value 1 4) := fun n _ => value_eq _ _ n
    obtain ⟨S,p,u⟩ := (classify rule).mp off
    exact ⟨S,p,actual_nonempty p,u⟩
  · rintro ⟨_,p,_⟩ all
    obtain ⟨b,o⟩ := p.off
    obtain ⟨x,hx,d,z⟩ := all b
    exact o _ hx d z

end IMark.Long.SparseWaves.RayCode14
