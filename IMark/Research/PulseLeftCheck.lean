import IMark.Research.PulseLeft
import IMark.Research.LaneCheck

/-!
# Two small sample implications in the subtraction 1,4 game

The first implication compares the two samples on opposite sides
of several multiples. The second turns five marked samples into
a loss three heaps before the central multiple. Each test is at a
positive integer n, represented as k+1.
-/

namespace IMark.Long.Pulse.Left.Check

open ResidueHits
open ScaleChange (Rare)

def before (mode : Bool) : List Nat :=
  if mode then [12,216] else [4,6,9,12,18]

def after (mode : Bool) : List Nat :=
  if mode then [24,72,108,216] else []

structure Failure (mode : Bool) (n : Nat) : Prop where
  earlier : ∀ a ∈ before mode, Rare 1 (a*n) ↔ mode = false
  later : ∀ a ∈ after mode, Rare 1 (a*n+1)
  miss : mode = false → ¬ L (360*n)

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def sample (mode : Bool) (a b : Nat) : Option Clause :=
  if b = 0 ∧ 0 < a ∧ a ∈ before mode then some [⟨⟨30*a,30*a-13⟩,!mode⟩]
  else if b = 1 ∧ a ∈ after mode then some [⟨⟨30*a,30*a+17⟩,true⟩]
  else none

def input (mode : Bool) (r : Nat) : Option Clause :=
  if r%8 = 1 then sample mode (r/16) (r/8%2)
  else if r%8 = 7 ∧ mode = false then some [⟨⟨360,357⟩,false⟩]
  else LaneGrid.Check.standard game (point (r/8)) (r%8)

variable {mode : Bool} {k n r a b : Nat} {c : Clause}

private theorem samples (h : Failure mode (k+1)) (he : sample mode a b = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold sample at he
  split at he
  · rename_i ok
    cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    have eq : 30*a*k+(30*a-13) = 30*(a*(k+1))-13 := by
      rw [← Nat.mul_assoc 30, Nat.mul_succ]
      omega
    have condition := h.earlier a ok.2.2
    unfold LaneGrid.Check.truth Point.atIndex game
    simp only [eq]
    cases mode <;> simp [ScaleChange.Rare,ScaleChange.Bit,ScaleChange.offset] at condition ⊢ <;>
      exact condition
  split at he
  · rename_i ok
    cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    have eq : 30*a*k+(30*a+17) = 30*(a*(k+1)+1)-13 := by
      rw [Nat.mul_succ 30,← Nat.mul_assoc 30,Nat.mul_succ]
      omega
    change value 1 4 (30*a*k+(30*a+17)) = 0
    rw [eq]
    exact h.later a ok.2
  contradiction

private theorem initial (h : Failure mode (k+1)) (he : input mode r = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at he
  split at he
  · exact samples h he
  split at he
  · rename_i ok
    cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    change value 1 4 (360*k+357) ≠ 0
    rw [show 360*k+357 = 360*(k+1)-3 by omega]
    exact h.miss ok.2
  exact LaneGrid.Check.standard_sound (s := game) (by change Rank.Star 1 4; unfold Rank.Star; omega) he

theorem sound (hn : 0 < n) (h : Failure mode n) {data : List Step}
    (ok : UnitProof.check (input mode) data = true) : False := by
  cases n with
  | zero => omega
  | succ k =>
    exact UnitProof.sound (fun _ _ he => initial h he) (by
      intro l
      unfold LaneGrid.Check.truth Literal.flip
      cases e : l.positive <;> simp) ok

end IMark.Long.Pulse.Left.Check
