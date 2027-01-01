import IMark.Research.PulsePeriod
import IMark.Research.LaneCheck

/-!
# A bounded set of sample returns detects a reset

There are ten tests in game 1,4 and twelve in game 2,3. A pair
(a,q) in the table compares sample q with sample a*n+q. Only the
first four positive samples are used as references. The checker
derives three genuine losing heaps from these comparisons.
-/

namespace IMark.Long.Pulse

open ScaleChange (Rare offset)

def tests (u : Nat) : List (Nat × Nat) :=
  if u = 1 then [(1,1),(2,1),(3,1),(3,2),(4,1),(4,2),(6,1),(6,2),(6,4),(12,4)]
  else [(3,1),(4,1),(6,1),(6,2),(9,1),(12,1),(12,2),(12,3),(18,1),(18,2),(36,3),(36,4)]

def Returns (u n : Nat) : Prop :=
  ∀ a q, (a,q) ∈ tests u → (Rare u q ↔ Rare u (a*n+q))

def TripleHit (u n : Nat) : Prop :=
  if u = 1 then Z 1 (60*n+17) ∧ Z 1 (60*n+19) ∧ Z 1 (90*n+27)
  else Z 2 (90*n+25) ∧ Z 2 (90*n+26) ∧ Z 2 (60*n+17)

theorem test_limits {u a q : Nat} (ok : (a,q) ∈ tests u) :
    1 ≤ a ∧ a ≤ 36 ∧ 1 ≤ q ∧ q ≤ 4 := by
  unfold tests at ok
  split at ok <;> simp at ok <;> omega

namespace ResetTest

open ResidueHits

private def game (u : Nat) : LaneGrid.Check.Spec := ⟨u,5-u,0,0,0⟩

private def wanted (u q : Nat) : Bool :=
  if u = 1 then decide (q ≤ 2) else decide (q = 2 ∨ q = 3)

private def sample (u a q : Nat) : Option Clause :=
  if (a,q) ∈ tests u then some [⟨⟨30*a,30*(a+q)-offset u⟩,wanted u q⟩]
  else none

private def target (u : Nat) : Clause :=
  if u = 1 then [⟨⟨60,77⟩,false⟩,⟨⟨60,79⟩,false⟩,⟨⟨90,117⟩,false⟩]
  else [⟨⟨90,115⟩,false⟩,⟨⟨90,116⟩,false⟩,⟨⟨60,77⟩,false⟩]

def input (u r : Nat) : Option Clause :=
  if r%8 = 1 then sample u (r/64) (r/8%8)
  else if r%8 = 7 then some (target u)
  else LaneGrid.Check.standard (game u) (point (r/8)) (r%8)

variable {u n r a q k : Nat} {c : Clause}

private def opening (u : Nat) :=
  if u = 1 then 0xa4a149429285290a490a5294a4a10a5
  else 0x308c6118c31886230c606318c6230863

private theorem start (g : u = 1 ∨ u = 2) :
    Sparse.Known u (5-u) ⟨0,128,opening u⟩ :=
  Sparse.base_sound (by omega) (by omega) (by rcases g with rfl|rfl <;> decide +kernel)

theorem zero (g : u = 1 ∨ u = 2) : TripleHit u 0 := by
  have read (t : Nat) (small : t < 128) (ok : (opening u).testBit t = true) : Z u t := by
    have a := (start g t small).mp ok
    simpa using a
  rcases g with rfl|rfl <;> simp only [TripleHit,ite_true,Nat.mul_zero,Nat.zero_add,
    show ¬ 2 = 1 by decide,ite_false] <;>
    exact ⟨read _ (by decide) (by decide +kernel),read _ (by decide) (by decide +kernel),
      read _ (by decide) (by decide +kernel)⟩

private theorem reference (g : u = 1 ∨ u = 2) (lo : 1 ≤ q) (hi : q ≤ 4) :
    ScaleChange.Bit u q ↔ wanted u q = true := by
  have known := start g (30*q-offset u) (by change 30*q-offset u < 128; omega)
  change (opening u).testBit (30*q-offset u) = true ↔ value u (5-u) (0+(30*q-offset u)) = 0 at known
  rw [Nat.zero_add] at known
  apply known.symm.trans
  rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl|rfl|rfl|rfl <;>
    rcases g with rfl|rfl <;> decide +kernel

private theorem samples (g : u = 1 ∨ u = 2) (h : Returns u (k+1))
    (he : sample u a q = some c) :
    UnitProof.Holds (LaneGrid.Check.truth (game u) k) c := by
  unfold sample at he
  split at he <;> try contradiction
  rename_i ok
  cases he
  obtain ⟨_,_,lo,hi⟩ := test_limits ok
  have val := h a q ok
  have bit : ScaleChange.Bit u (a*(k+1)+q) ↔ wanted u q = true := by
    apply Iff.trans _ (reference g lo hi)
    unfold Rare at val
    split at val
    · exact val.symm
    exact Classical.byContradiction fun bad => bad (by grind)
  refine ⟨_,List.mem_singleton_self _,?_⟩
  have eq : 30*a*k+(30*(a+q)-offset u) = 30*(a*(k+1)+q)-offset u := by
    rw [Nat.mul_succ a,Nat.mul_add 30 (a*k+a),Nat.mul_add 30 (a*k),
      ← Nat.mul_assoc 30 a]
    unfold offset
    omega
  unfold LaneGrid.Check.truth game Point.atIndex
  simp only [eq]
  unfold ScaleChange.Bit at bit
  split
  · exact bit.mpr (by assumption)
  exact fun z => by apply ‹¬ wanted u q = true›; exact bit.mp z

private theorem denied (g : u = 1 ∨ u = 2) (bad : ¬ TripleHit u (k+1)) :
    UnitProof.Holds (LaneGrid.Check.truth (game u) k) (target u) := by
  rcases g with rfl|rfl <;>
    simp [UnitProof.Holds, LaneGrid.Check.truth, game, target, Point.atIndex,
      TripleHit, Nat.mul_succ, Nat.add_assoc, Z] at bad ⊢ <;> grind

private theorem initial (g : u = 1 ∨ u = 2) (h : Returns u (k+1))
    (bad : ¬ TripleHit u (k+1)) (he : input u r = some c) :
    UnitProof.Holds (LaneGrid.Check.truth (game u) k) c := by
  unfold input at he
  split at he
  · exact samples g h he
  split at he
  · cases he
    exact denied g bad
  exact LaneGrid.Check.standard_sound (s := game u)
    (by change Rank.Star u (5-u); unfold Rank.Star; omega) he

theorem sound (g : u = 1 ∨ u = 2) {data : List Step}
    (ok : UnitProof.check (input u) data = true) (h : Returns u n) : TripleHit u n := by
  cases n with
  | zero => exact zero g
  | succ k =>
    apply Classical.byContradiction
    intro bad
    exact UnitProof.sound (fun _ _ he => initial g h bad he) (by
      intro l
      unfold LaneGrid.Check.truth Literal.flip
      cases e : l.positive <;> simp) ok

end ResetTest
end IMark.Long.Pulse
