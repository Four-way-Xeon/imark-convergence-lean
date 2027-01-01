import IMark.Research.CrossRestart
import IMark.Research.CrossTests

/-!
# A diagonal one-bit comparison with a common start and a common delay

At a single destination each game reports whether a restart can
still change the zero bit. If one game's flag implies the other's
at every start, the first game has a uniform bound. The delay
need only be at least 74 and can have any residue modulo 36.

The converse works with every sufficiently large delay.
-/

namespace IMark.Long.Cross.Restart

open Rank SplitCount

variable {u v a c d T : Nat}

/-- The other game has subtractions 3-u and 7-v. -/
def Dominated (u v d : Nat) :=
  ∀ a, Split u v a d → Split (3-u) (7-v) a d

def Block (u v a d : Nat) :=
  Ready a d ∧ Sub u v (3-u) (7-v) a a d d

def Equal (d : Nat) := ∀ a, Split 1 4 a d ↔ Split 2 3 a d

theorem no_split (g : Star u v) (bound : PaperBound u v c) (hd : c ≤ d) :
    ¬ Split u v a d := by
  rintro ⟨f,hf,bad⟩
  have eq := zero_of_bound g bound a _ _ (zero_tracks hf)
    (zero_tracks (real_follows g.pos.1 g.pos.2 a)) (a+d) (by omega)
  apply bad
  simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp eq

theorem Block.inactive (g : Star u v) (h : Block u v a d) : ¬ Active u v a d := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact first h.1 h.1 h.2
  exact second h.1 h.1 h.2

theorem align (a : Nat) (hd : 74 ≤ d) : ∃ b, a ≤ b ∧ b ≤ a+35 ∧ Ready b d := by
  exact ⟨36*((a+d+35)/36)-d,by omega,by omega,by unfold Ready; omega⟩

theorem aligned_guess (g : Star u v) (hd : 74 ≤ d)
    (clear : ∀ b, Ready b d → ¬ Active u v b d) : ZeroGuess u v (d+101) := by
  intro a
  obtain ⟨b,lo,hi,r⟩ := align a hd
  have hf : Follows u v b (guess u v a 0) :=
    fun _ h => (guess_zero_legal g a).1 _ (by omega)
  exact (idle g (clear b r) hf).later (by omega)

theorem Dominated.bound (g : Star u v) (h : Dominated u v d) (hd : 74 ≤ d) :
    PaperBound u v (deadline u (d+101)) := by
  apply restore g
  apply aligned_guess g hd
  exact fun _ r => Block.inactive g ⟨r,fun _ _ => h _⟩

theorem adaptive (g : Star u v)
    (test : ∀ a, ∃ d, d ≤ T ∧ Block u v a d) :
    PaperBound u v (deadline u (T+66)) := by
  apply restore g
  intro a
  obtain ⟨d,cap,ok⟩ := test a
  exact (idle g (ok.inactive g) (guess_zero_legal g a).1).later (by omega)

/-- One-sided domination detects the corresponding uniform question. -/
theorem uniform_iff (g : Star u v) :
    Uniform u v ↔ ∃ d, 74 ≤ d ∧ Dominated u v d := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c+74,by omega,fun _ z => False.elim (no_split g h (by omega) z)⟩
  rintro ⟨_,hd,test⟩
  exact ⟨_,test.bound g hd⟩

theorem Equal.bounds (h : Equal d) (hd : 74 ≤ d) :
    PaperBound 1 4 (d+594) ∧ PaperBound 2 3 (2*d+887) := by
  have a : Dominated 1 4 d := fun i => (h i).mp
  have b : Dominated 2 3 d := fun i => (h i).mpr
  have z := b.bound (.inr ⟨rfl,rfl⟩) hd
  rw [show deadline 2 (d+101)=2*d+887 by change 2*(d+101)+685=_; omega] at z
  exact ⟨a.bound (.inl ⟨rfl,rfl⟩) hd,z⟩

theorem uniform_both :
    (Uniform 1 4 ∧ Uniform 2 3) ↔ ∃ d, 74 ≤ d ∧ Equal d := by
  constructor
  · rintro ⟨⟨c,h⟩,⟨e,k⟩⟩
    refine ⟨c+e+74,by omega,?_⟩
    intro i
    exact iff_of_false (no_split (.inl ⟨rfl,rfl⟩) h (by omega))
      (no_split (.inr ⟨rfl,rfl⟩) k (by omega))
  rintro ⟨d,hd,pass⟩
  exact ⟨⟨_,(pass.bounds hd).1⟩,⟨_,(pass.bounds hd).2⟩⟩

private theorem wait_for (h : Pointwise u v) (a n : Nat) :
    ∃ T, ∀ j, j < n → ∀ d, T ≤ d → ¬ Split u v (a+30+j) d := by
  induction n with
  | zero => exact ⟨0,by intros; omega⟩
  | succ n ih =>
    obtain ⟨t,earlier⟩ := ih
    obtain ⟨s,last⟩ := h (a+30+n)
    refine ⟨max t s,?_⟩
    intro j hj d hd
    by_cases e : j=n
    · subst j
      rintro ⟨f,hf,bad⟩
      exact bad (by rw [last f hf _ (by omega)])
    exact earlier _ (by omega) d (by omega)

private theorem delay (a T : Nat) : ∃ d, T ≤ d ∧ Ready a d := by
  exact ⟨36*((a+T+144)/36)-a,by omega,by unfold Ready; omega⟩

theorem pointwise_iff (g : Star u v) :
    Pointwise u v ↔ ∀ a, ∃ d, Block u v a d := by
  constructor
  · intro pw a
    obtain ⟨T,all⟩ := wait_for pw a 40
    obtain ⟨d,hd,r⟩ := delay a T
    exact ⟨d,r,fun j hj z => False.elim (all j hj d hd z)⟩
  intro tests
  apply (pointwise_iff_correct g).mpr
  intro a
  obtain ⟨d,ok⟩ := tests a
  exact ⟨_,idle g (ok.inactive g) (guess_zero_legal g a).1⟩

theorem pointwise_both :
    (Pointwise 1 4 ∧ Pointwise 2 3) ↔ ∀ a, ∃ d, Ready a d ∧
      ∀ j, j < 40 → (Split 1 4 (a+30+j) d ↔ Split 2 3 (a+30+j) d) := by
  constructor
  · rintro ⟨h,k⟩ a
    obtain ⟨T,l⟩ := wait_for h a 40
    obtain ⟨S,r⟩ := wait_for k a 40
    obtain ⟨d,hd,ok⟩ := delay a (T+S)
    exact ⟨d,ok,fun j hj => iff_of_false (l j hj d (by omega)) (r j hj d (by omega))⟩
  intro all
  constructor
  · apply (pointwise_iff (.inl ⟨rfl,rfl⟩)).mpr
    intro a
    obtain ⟨d,ok,eq⟩ := all a
    exact ⟨d,ok,fun j hj => (eq j hj).mp⟩
  apply (pointwise_iff (.inr ⟨rfl,rfl⟩)).mpr
  intro a
  obtain ⟨d,ok,eq⟩ := all a
  exact ⟨d,ok,fun j hj => (eq j hj).mpr⟩

end IMark.Long.Cross.Restart
