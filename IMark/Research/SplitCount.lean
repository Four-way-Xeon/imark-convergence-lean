import IMark.Research.SplitCountCore
import IMark.Research.SplitCountBook14
import IMark.Research.SplitCountBook23
import IMark.Stars

/-!
# Uniform convergence from at least half the outcomes correct

There are two tests. The first reads one aligned block at each start,
after an initial wait independent of that start. The second counts the
first L outcomes starting at the first guessed value. Its minimum
lengths here are sufficient cutoffs, with no claim of optimality.
In each case only the all-zero seed and the true zero bit are used.
-/

namespace IMark.Long.SplitCount

open Rank Tracks

variable {u v a b i L c T : Nat} {f g : Nat → Nat} {s : Spec}

theorem verified14 : Verified row14 :=
  ⟨by unfold Spec.Valid row14; decide, fun _ h => Game14.impossible h⟩

theorem verified23 : Verified row23 :=
  ⟨by unfold Spec.Valid row23; decide, fun _ h => Game23.impossible h⟩

theorem local14 (hf : Follows 1 4 a f) (hg : Follows 1 4 a g)
    (hb : 108 ≤ b) (align : 108 ∣ b) (before : a+4 ≤ b)
    (half : errors f g (b+81) 108 ≤ 54) :
    SameFrom f g (b+189) :=
  verified14.local_test hf hg hb align before (by change 2*errors f g (b+81) 108 ≤ 108;omega)

theorem local23 (hf : Follows 2 3 a f) (hg : Follows 2 3 a g)
    (hb : 108 ≤ b) (align : 36 ∣ b) (before : a+3 ≤ b)
    (half : errors f g (b+19) 36 ≤ 18) :
    SameFrom f g (b+55) :=
  verified23.local_test hf hg hb align before (by change 2*errors f g (b+19) 36 ≤ 36;omega)

/-- A prefix bound works for arbitrary initial guesses, not just
the all-zero vs true comparison. -/
theorem majority14 (hf : Follows 1 4 a f) (hg : Follows 1 4 a g)
    (large : 22221 ≤ L) (half : 2*errors f g a L ≤ L) : SameFrom f g (a+L) := by
  apply verified14.prefix_test (t := 297) hf hg (by decide) (by omega) _ half
  change L < 2*((L-297)/108*55)
  omega

theorem majority23 (hf : Follows 2 3 a f) (hg : Follows 2 3 a g)
    (large : 3763 ≤ L) (half : 2*errors f g a L ≤ L) : SameFrom f g (a+L) := by
  apply verified23.prefix_test (t := 163) hf hg (by decide) (by omega) _ half
  change L < 2*((L-163)/36*19)
  omega

def threshold (u : Nat) := if u = 1 then 22221 else 3763

def PrefixHalf (u v L : Nat) : Prop :=
  ∀ a, 2*errors (guess u v a 0) (value u v) a L ≤ L

theorem bound_prefix (h : Star u v) (hc : PaperBound u v c) (hl : 2*c ≤ L) :
    PrefixHalf u v L := by
  intro a
  have tail : SameFrom (guess u v a 0) (value u v) (a+c) := by
    intro n hn
    rw [hc.tail h.pos.1 h.pos.2 (guess_zero_legal h a)
      (real_legal h.pos.1 h.pos.2 a) hn]
  have := tail.prefix_bound (n := L) (by omega)
  omega

theorem guess_of_prefix (h : Star u v) (hl : threshold u ≤ L) (test : PrefixHalf u v L) :
    ZeroGuess u v L := by
  intro a
  have hf := (guess_zero_legal h a).1
  have hg := real_follows h.pos.1 h.pos.2 a
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact majority14 hf hg hl (test a)
  exact majority23 hf hg hl (test a)

def deadline (u c : Nat) := if u = 1 then c+493 else 2*c+685

theorem restore (h : Star u v) (g : ZeroGuess u v c) : PaperBound u v (deadline u c) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Stars.from_guess14 g
  exact Stars.from_guess23 g

theorem of_prefix (h : Star u v) (hl : threshold u ≤ L) (test : PrefixHalf u v L) :
    PaperBound u v (deadline u L) :=
  restore h (guess_of_prefix h hl test)

theorem uniform_iff_prefix (h : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ L, threshold u ≤ L ∧ PrefixHalf u v L := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨threshold u+2*c,by omega,bound_prefix h hc (by omega)⟩
  rintro ⟨L,hl,test⟩
  exact ⟨_,of_prefix h hl test⟩

/-- First aligned base strictly after a+T. -/
def nextBase (w a T : Nat) := w*((a+T)/w+1)

def blockWidth (u : Nat) := if u = 1 then 108 else 36
def offset (u : Nat) := if u = 1 then 81 else 19

/-- Only one short block needs to score at least one half at
each start. T is shared by all starts. -/
def WindowHalf (u v T : Nat) : Prop :=
  ∀ a, 2*errors (guess u v a 0) (value u v)
    (nextBase (blockWidth u) a T+offset u) (blockWidth u) ≤ blockWidth u

theorem window_of_bound (h : Star u v) (hc : PaperBound u v c) (hT : c ≤ T) :
    WindowHalf u v T := by
  intro a
  have w : 0 < blockWidth u := by unfold blockWidth;split <;> decide
  have t : a+T < nextBase (blockWidth u) a T := Nat.lt_mul_div_succ _ w
  have tail : SameFrom (guess u v a 0) (value u v) (nextBase (blockWidth u) a T+offset u) := by
    intro n hn
    rw [hc.tail h.pos.1 h.pos.2 (guess_zero_legal h a)
      (real_legal h.pos.1 h.pos.2 a) (by omega : a+c ≤ n)]
  rw [tail.cost]
  omega

theorem guess_of_window (h : Star u v) (ht : 108 ≤ T) (test : WindowHalf u v T) :
    ZeroGuess u v (T+2*blockWidth u+offset u) := by
  intro a
  let W := blockWidth u
  let b := nextBase W a T
  have w : 0 < W := by unfold W blockWidth;split <;> decide
  have t : a+T < b := Nat.lt_mul_div_succ _ w
  have r : b ≤ a+T+W := by
    unfold b nextBase
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have align : W ∣ b := Nat.dvd_mul_right _ _
  have hf := (guess_zero_legal h a).1
  have hg := real_follows h.pos.1 h.pos.2 a
  have ok : 2*errors (guess u v a 0) (value u v) (b+offset u) W ≤ W := test a
  change SameFrom _ _ (a+(T+2*W+offset u))
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change 2*errors _ _ (b+81) 108 ≤ 108 at ok
    change b ≤ a+T+108 at r
    apply (local14 hf hg (by omega) align (by omega) (by omega)).later
    change b+189 ≤ a+(T+2*108+81)
    omega
  change 2*errors _ _ (b+19) 36 ≤ 36 at ok
  change b ≤ a+T+36 at r
  apply (local23 hf hg (by omega) align (by omega) (by omega)).later
  change b+55 ≤ a+(T+2*36+19)
  omega

theorem of_window (h : Star u v) (ht : 108 ≤ T) (test : WindowHalf u v T) :
    PaperBound u v (deadline u (T+2*blockWidth u+offset u)) :=
  restore h (guess_of_window h ht test)

theorem uniform_iff_window (h : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ T, 108 ≤ T ∧ WindowHalf u v T := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨108+c,by omega,window_of_bound h hc (by omega)⟩
  rintro ⟨T,ht,test⟩
  exact ⟨_,of_window h ht test⟩

end IMark.Long.SplitCount
