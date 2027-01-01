import IMark.Research.CrossLocal
import IMark.Research.SplitCount
import IMark.Research.Pointwise

/-!
# Classification of joint 32-position tests

Use the legal all-zero guess against the truth in each game. The
starting heaps are independent. An alarm rule is any subset of the
three nonzero pairs of error flags. The responses at 10, 01 and 11
respectively require game one, game two, or at least one of the games
to converge. All requirements from a rule hold simultaneously.

For a uniform bound a single waiting time works for all starts.
For pointwise convergence it may depend on both starts. The converse
implications tolerate independent, adaptively chosen delays.
-/

namespace IMark.Long.Cross

open Rank SplitCount Tracks

variable {R : Bool → Bool → Prop} {A B C D : Prop} {u v a t c : Nat}

theorem Reads.mono (h : Reads R A B) (f : A → C) (g : B → D) : Reads R C D :=
  ⟨fun p => f (h.1 p),fun p => g (h.2.1 p),fun p => (h.2.2 p).imp f g⟩

private theorem Reads.witness {L M : Nat → Prop}
    (h : Reads R (∃ n, L n) (∃ n, M n)) : ∃ m n, Reads R (L m) (M n) := by
  have pick (P : Nat → Prop) : ∃ m, (∃ n, P n) → P m := by
    by_cases e : ∃ n, P n
    · obtain ⟨m,hm⟩ := e
      exact ⟨m,fun _ => hm⟩
    exact ⟨0,fun h => False.elim (e h)⟩
  obtain ⟨m,hm⟩ := pick L
  obtain ⟨n,hn⟩ := pick M
  exact ⟨m,n,h.mono hm hn⟩

private theorem Reads.every {L M : Nat → Prop}
    (h : ∀ a b, Reads R (L a) (M b)) : Reads R (∀ a, L a) (∀ b, M b) := by
  refine ⟨fun p a => (h a 0).1 p,fun p b => (h 0 b).2.1 p,?_⟩
  intro p
  by_cases g : ∀ a, L a
  · exact .inl g
  obtain ⟨a,ha⟩ := Classical.not_forall.mp g
  exact .inr fun b => ((h a b).2.2 p).resolve_left ha

/-- A multiple of 36 lying 73 through 108 steps after the nominal time. -/
def origin (a t : Nat) := 36*((a+t+108)/36)

def probe (g : Star u v) (a t : Nat) : Pair u v where
  start := a
  base := origin a t
  large := by unfold origin; omega
  aligned := Nat.dvd_mul_right _ _
  after := by unfold Star at g; unfold origin; omega
  f := guess u v a 0
  g := value u v
  left := (guess_zero_legal g a).1
  right := real_follows g.pos.1 g.pos.2 a

def first (a t : Nat) : Pair 1 4 := probe (.inl ⟨rfl,rfl⟩) a t
def second (b t : Nat) : Pair 2 3 := probe (.inr ⟨rfl,rfl⟩) b t

def Test (R : Bool → Bool → Prop) (a b t s : Nat) :=
  Quiet R (first a t) (second b s)

/-- The time and start are measured in heaps, before alignment. -/
def Settled (u v a n : Nat) := SameFrom (guess u v a 0) (value u v) n

theorem early (g : Star u v) {n : Nat} (h : Settled u v a n)
    (le : n ≤ a+t) : (probe g a t).Stable 34 := by
  change SameFrom _ _ (origin a t+34)
  exact SameFrom.later h (by unfold origin; omega)

theorem late (g : Star u v) (h : (probe g a t).Stable 62) (le : t ≤ c) :
    Settled u v a (a+(c+170)) := by
  change SameFrom _ _ (origin a t+62) at h
  exact h.later (by unfold origin; omega)

private theorem bounded (g : Star u v) (h : PaperBound u v c) (le : c ≤ t) :
    (probe g a t).Stable 34 := by
  apply early g (n := a+c) _ (by omega)
  intro i hi
  rw [h.tail g.pos.1 g.pos.2 (guess_zero_legal g a) (real_legal g.pos.1 g.pos.2 a) hi]

/-- Adaptive tests with two independent bounded delays imply explicit
deadlines for the full numerical games. -/
theorem uniform_bound (h : ∀ a b, ∃ t s, t ≤ c ∧ s ≤ c ∧ Test R a b t s) :
    Reads R (PaperBound 1 4 (c+663)) (PaperBound 2 3 (2*c+1025)) := by
  have ok : Reads R (ZeroGuess 1 4 (c+170)) (ZeroGuess 2 3 (c+170)) := by
    apply Reads.every (L := fun a => Settled 1 4 a (a+(c+170)))
      (M := fun b => Settled 2 3 b (b+(c+170)))
    intro a b
    obtain ⟨t,s,ht,hs,pass⟩ := h a b
    exact (Quiet.rules pass).mono (fun x => late (.inl ⟨rfl,rfl⟩) x ht)
      (fun y => late (.inr ⟨rfl,rfl⟩) y hs)
  apply ok.mono
  · exact fun e => restore (.inl ⟨rfl,rfl⟩) e
  intro e
  have z := restore (.inr ⟨rfl,rfl⟩) e
  rwa [show deadline 2 (c+170) = 2*c+1025 by change 2*(c+170)+685 = _; omega] at z

def Uniform (u v : Nat) := ∃ c, PaperBound u v c

theorem uniform_iff (good : ¬ R false false) :
    Reads R (Uniform 1 4) (Uniform 2 3) ↔ ∃ t, ∀ a b, Test R a b t t := by
  constructor
  · intro h
    obtain ⟨c,d,hw⟩ := Reads.witness h
    refine ⟨c+d,fun a b => quiet_of_rules good ?_⟩
    exact hw.mono (fun e => bounded (.inl ⟨rfl,rfl⟩) e (by omega : c ≤ c+d))
      (fun e => bounded (.inr ⟨rfl,rfl⟩) e (by omega : d ≤ c+d))
  rintro ⟨t,h⟩
  exact (uniform_bound (c := t) (fun a b =>
    ⟨t,t,by omega,by omega,h a b⟩)).mono (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)

/-- For pointwise convergence, adaptive waiting need not be bounded. -/
theorem pointwise_of_tests (h : ∀ a b, ∃ t s, Test R a b t s) :
    Reads R (Pointwise 1 4) (Pointwise 2 3) := by
  have ok : Reads R (EventuallyCorrect 1 4) (EventuallyCorrect 2 3) := by
    apply Reads.every (L := fun a => ∃ t, Settled 1 4 a t)
      (M := fun b => ∃ s, Settled 2 3 b s)
    intro a b
    obtain ⟨t,s,pass⟩ := h a b
    exact (Quiet.rules pass).mono (fun x => ⟨_,x⟩) (fun y => ⟨_,y⟩)
  exact ok.mono (pointwise_iff_correct (.inl ⟨rfl,rfl⟩)).mpr
    (pointwise_iff_correct (.inr ⟨rfl,rfl⟩)).mpr

theorem pointwise_iff (good : ¬ R false false) :
    Reads R (Pointwise 1 4) (Pointwise 2 3) ↔ ∀ a b, ∃ t, Test R a b t t := by
  constructor
  · intro h a b
    have hold : Reads R (∃ t, Settled 1 4 a t) (∃ t, Settled 2 3 b t) :=
      h.mono (fun e => (pointwise_iff_correct (.inl ⟨rfl,rfl⟩)).mp e a)
        (fun e => (pointwise_iff_correct (.inr ⟨rfl,rfl⟩)).mp e b)
    obtain ⟨c,d,hw⟩ := hold.witness
    refine ⟨c+d,quiet_of_rules good ?_⟩
    exact hw.mono (fun e => early (.inl ⟨rfl,rfl⟩) e (by omega : c ≤ a+(c+d)))
      (fun e => early (.inr ⟨rfl,rfl⟩) e (by omega : d ≤ b+(c+d)))
  intro h
  exact pointwise_of_tests fun a b => by
    obtain ⟨t,pass⟩ := h a b
    exact ⟨t,t,pass⟩

end IMark.Long.Cross
