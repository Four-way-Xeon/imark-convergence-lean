import IMark.Research.ComplexityDriverZero
import IMark.Research.Transfer14
import IMark.Research.Transfer23

/-!
# A certified outcome-only decision procedure for the starred games

The transfer theorems identify uniform convergence with synchronization
of the zero layer. Here a candidate for that layer is checked by a finite
certificate, then used to drive a memory of only 16 or 8 states. The
procedure returns none when candidate verification fails. No candidate
for the actual starred outcome sequences is provided by this theorem.
-/

namespace IMark.Driven

open IMark.Long

variable {b M L u v a k : Nat} {p B : Nat → Bool}

namespace Binary

def tick (u v : Nat) (letter : Bool) : Endo (2^v) :=
  fun x => ⟨Rank.step u v letter x.val % 2^v, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def update (u v : Nat) (B : Nat → Bool) (n : Nat) := tick u v (B n)

theorem moves_frame (g : Rank.Star u v) (hp : Rank.Tracks u v a B p)
    (x : Fin (2^v)) (hx : Rank.frame u p a = x.val) (k : Nat) :
    (steps (update u v B) (a+v) k x).val = Rank.frame u p (a+k) := by
  induction k with
  | zero => exact hx.symm
  | succ k ih =>
    change Rank.step u v (B (a+v+k)) (steps (update u v B) (a+v) k x).val % 2^v = _
    rw [ih,Nat.add_right_comm a v k,← hp.slide g (by omega),
      Nat.mod_eq_of_lt (Rank.frame_lt g _ _), Nat.add_assoc]

theorem reset_iff (g : Rank.Star u v) :
    Reset (update u v B) (a+v) k ↔ Rank.Reset u v B a k := by
  constructor
  · intro h p q hp hq
    have e := h ⟨_,Rank.frame_lt g p a⟩ ⟨_,Rank.frame_lt g q a⟩
    exact (moves_frame g hp _ rfl k).symm.trans
      ((congrArg Fin.val e).trans (moves_frame g hq _ rfl k))
  · intro h x y
    have hx := Rank.fromBits_tracks g B a x.val
    have hy := Rank.fromBits_tracks g B a y.val
    apply Fin.ext
    rw [moves_frame g hx x (Rank.fromBits_frame g x.isLt),
      moves_frame g hy y (Rank.fromBits_frame g y.isLt)]
    exact h _ _ hx hy

theorem uniform_iff (g : Rank.Star u v) :
    Uniform (update u v B) ↔ ∃ k, Rank.Sync u v k B := by
  constructor
  · rintro ⟨k,h⟩
    have hv := g.pos
    exact ⟨k,fun a => (Rank.reset_iff g).mp ((reset_iff g).mp (h (a+v) (by omega)))⟩
  · rintro ⟨k,h⟩
    refine ⟨v+k,?_⟩
    intro n _
    exact reset_inside ((reset_iff g).mpr ((Rank.reset_iff g).mpr (h n))) (by omega) (by omega)

theorem uniform_game (g : Rank.Star u v) :
    Uniform (update u v (Rank.block u v 0)) ↔ ∃ c, Long.PaperBound u v c := by
  rw [uniform_iff g]
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Rank.bound_iff_zero14.symm
  · exact Rank.bound_iff_zero23.symm

end Binary

/-- Only a zero in the list is relevant to this driver. -/
def Source.binary (A : Source b M) (u v : Nat) : Driver b M (2^v) :=
  ⟨A.graph,fun q => Binary.tick u v (decide (0 ∈ A.emit q))⟩

namespace Candidate

variable (C : Candidate b M) (hb : 1 < b) (g : Rank.Star u v)

def rules (g : Rank.Star u v) := Rules.pair23 g.pos.1 g.pos.2

def binaryDriver (g : Rank.Star u v) (L : Nat) : Driver b (L+1) (2^v) :=
  (C.source hb (rules g) L).binary u v

theorem reads_binary (h : C.verifyZero hb (rules g) L = true) :
    (C.binaryDriver hb g L).Reads hb (Binary.update u v (Rank.block u v 0)) := by
  intro m _
  have he := C.zero_inputs hb (rules g) h m
  have hr : (rules g).inputs = Long.divValues u v := Rules.inputs_long g.pos.1 g.pos.2
  rw [hr] at he
  apply congrArg (Binary.tick u v)
  apply Bool.eq_iff_iff.mpr
  simp only [Rank.block,decide_eq_true_eq,Nat.not_lt_zero,false_or]
  exact he

/-- Reject unsupported candidates. Otherwise make a definitive decision
using only the outcome automaton and the finite memory. -/
def zeroVerdict (g : Rank.Star u v) (L : Nat) : Option Bool :=
  if C.verifyZero hb (rules g) L then some (C.binaryDriver hb g L).check else none

theorem zero_sound {answer : Bool} (h : C.zeroVerdict hb g L = some answer) :
    answer = true ↔ ∃ c, Long.PaperBound u v c := by
  unfold zeroVerdict at h
  split at h
  · rename_i hv
    obtain rfl := Option.some.inj h
    exact ((C.binaryDriver hb g L).decides hb (C.reads_binary hb g hv)).trans
      (Binary.uniform_game g)
  · contradiction

/-- A candidate matching the true outcome sequence is sufficient for a
finite, conclusive answer. No full-value automaticity is required. -/
theorem zero_conclusive :
    (∃ L answer, C.zeroVerdict hb g L = some answer) ↔
      C.Leading hb ∧ ∀ n, C.val hb n = 0 ↔ Long.value u v n = 0 := by
  have ev : (rules g).value = Long.value u v := by
    unfold rules Rules.pair23
    rw [Rules.value_pair,Residue.value_23]
  have eq := C.zero_certificate_iff hb (rules g)
  unfold Outcomes at eq
  rw [ev] at eq
  rw [← eq]
  constructor
  · rintro ⟨l,ans,h⟩
    unfold zeroVerdict at h
    split at h
    · exact ⟨l,by assumption⟩
    · contradiction
  · rintro ⟨l,h⟩
    exact ⟨l,_,by rw [zeroVerdict,ite_eq_left h]⟩

end Candidate

end IMark.Driven
