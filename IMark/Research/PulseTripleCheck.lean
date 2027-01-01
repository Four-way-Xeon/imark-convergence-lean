import IMark.Research.PulseLeftBack

/-!
# A verifier for the three ternary chain rules

A sample at relative scale a is taken at m = a*b*n, where b is
the specified base and n = k+1 is arbitrary. Only three offsets
from 30m are needed. The target is a loss at 30*goal*b*n-3.
-/

namespace IMark.Long.Pulse.Left

open ScaleChange (Rare)

def V (m : Nat) := L (30*m)

namespace Triple

open ResidueHits

structure Spec where
  b : Nat
  earlier : List Nat
  later : List Nat
  left : List Nat
  goal : Nat

def double : Spec := ⟨48,[],[],[1,3,9,27,81],18⟩
def adjacent : Spec := ⟨36,[1,3,9,81],[9,27],[],1⟩
def paired : Spec := ⟨18,[2,6,18,27,54],[],[],2⟩

structure Given (s : Spec) (m : Nat) : Prop where
  earlier : ∀ a ∈ s.earlier, Rare 1 (a*m)
  later : ∀ a ∈ s.later, Rare 1 (a*m+1)
  left : ∀ a ∈ s.left, V (a*m)

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def sample (s : Spec) (a t : Nat) : Option Clause :=
  let u := 30*(a*s.b)
  if 0 < a ∧ t = 0 ∧ a ∈ s.earlier then some [⟨⟨u,u-13⟩,true⟩]
  else if t = 1 ∧ a ∈ s.later then some [⟨⟨u,u+17⟩,true⟩]
  else if 0 < a ∧ t = 2 ∧ a ∈ s.left then some [⟨⟨u,u-3⟩,true⟩]
  else none

def input (s : Spec) (r : Nat) : Option Clause :=
  if r%8 = 1 then sample s (r/32) (r/8%4)
  else if r%8 = 7 then
    let u := 30*(s.goal*s.b)
    some [⟨⟨u,u-3⟩,false⟩]
  else LaneGrid.Check.standard game (point (r/8)) (r%8)

variable {s : Spec} {k n r a t : Nat} {c : Clause}

private theorem factor (a b k : Nat) :
    30*(a*(b*(k+1))) = 30*(a*b)*k+30*(a*b) := by
  rw [← Nat.mul_assoc a,← Nat.mul_assoc 30,Nat.mul_succ]

private theorem samples (hb : 0 < s.b) (h : Given s (s.b*(k+1)))
    (he : sample s a t = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold sample at he
  dsimp only at he
  split at he
  · rename_i ok
    have pos := Nat.mul_pos ok.1 hb
    cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    change Z 1 (30*(a*s.b)*k+(30*(a*s.b)-13))
    rw [show 30*(a*s.b)*k+(30*(a*s.b)-13) = 30*(a*(s.b*(k+1)))-13 by rw [factor]; omega]
    exact h.earlier a ok.2.2
  split at he
  · rename_i ok
    cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    change Z 1 (30*(a*s.b)*k+(30*(a*s.b)+17))
    rw [show 30*(a*s.b)*k+(30*(a*s.b)+17) = 30*(a*(s.b*(k+1))+1)-13 by
      rw [Nat.mul_succ 30,factor]; omega]
    exact h.later a ok.2
  split at he
  · rename_i ok
    have pos := Nat.mul_pos ok.1 hb
    cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    change Z 1 (30*(a*s.b)*k+(30*(a*s.b)-3))
    rw [show 30*(a*s.b)*k+(30*(a*s.b)-3) = 30*(a*(s.b*(k+1)))-3 by rw [factor]; omega]
    exact h.left a ok.2.2
  contradiction

private theorem initial (hb : 0 < s.b) (hg : 0 < s.goal) (h : Given s (s.b*(k+1)))
    (bad : ¬ V (s.goal*(s.b*(k+1)))) (he : input s r = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at he
  split at he
  · exact samples hb h he
  split at he
  · cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    have pos := Nat.mul_pos hg hb
    change ¬ Z 1 (30*(s.goal*s.b)*k+(30*(s.goal*s.b)-3))
    rw [show 30*(s.goal*s.b)*k+(30*(s.goal*s.b)-3) =
      30*(s.goal*(s.b*(k+1)))-3 by rw [factor]; omega]
    exact bad
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 1 4; unfold Rank.Star; omega) he

theorem sound (hb : 0 < s.b) (hg : 0 < s.goal) {data : List Step}
    (ok : UnitProof.check (input s) data = true)
    (hn : 0 < n) (h : Given s (s.b*n)) : V (s.goal*(s.b*n)) := by
  cases n with
  | zero => omega
  | succ k =>
    apply Classical.byContradiction
    intro bad
    exact UnitProof.sound (fun _ _ he => initial hb hg h bad he) (by
      intro l
      unfold LaneGrid.Check.truth Literal.flip
      cases e : l.positive <;> simp) ok

end Triple
end IMark.Long.Pulse.Left
