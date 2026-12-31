import IMark.Research.ProbeGenerator
import IMark.Research.ComplexityDriverHistory

/-!
# Pointwise and uniform convergence from the same periodic probes

A test window starting at a asks for one successful bit comparison at a
common delay T, simultaneously for starts a through a+2P−1. This one test
already gives a bound for every pair of plays started at a.

Pointwise convergence is equivalent to arbitrarily late successful windows,
allowing the delay to vary. For uniform convergence, successful windows
with bounded delays must occur with bounded gaps. Failure of the latter
gives arbitrarily large rectangles of failed windows, even arbitrarily far
out in the sequence. Both the two-guess and the one-guess vs truth tests
are supported by the same table.
-/

namespace IMark.Driven.Rules.ProbeWindows

variable {R : Rules} {a b n T P H C N A : Nat} {table f g : Nat → Nat} {truth : Bool}

/-- All legal plays started at a agree from a+T on. -/
def Settled (R : Rules) (a T : Nat) : Prop :=
  ∀ f g, R.Legal a f → R.Legal a g → ∀ n, a+T ≤ n → f n = g n

def Pointwise (R : Rules) : Prop := ∀ a, ∃ T, Settled R a T

/-- Set truth to true to compare with the true value, false for the
second prescribed play. The delay is measured from each individual start. -/
def Bit (R : Rules) (table : Nat → Nat) (truth : Bool) (a T : Nat) : Prop :=
  R.leftPlay table a (a+T) = R.target table a ↔
    (if truth then R.value (a+T) else R.rightPlay table a (a+T)) = R.target table a

def Pass (R : Rules) (table : Nat → Nat) (truth : Bool) (P a T : Nat) : Prop :=
  ∀ b, a ≤ b → b < a+2*P → Bit R table truth b T

private theorem lock (hf : R.Legal a f) (hg : R.Legal a g) (hb : a ≤ b)
    (equal : ∀ i < R.w, f (b+i) = g (b+i)) (hn : b ≤ n) : f n = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : b+R.w ≤ n
    · rw [hf.1 _ (by omega),hg.1 _ (by omega)]
      have steps : R.S.map (fun s => f (n-s)) = R.S.map (fun s => g (n-s)) := by
        apply List.map_congr_left
        intro s hs
        obtain ⟨_,_⟩ := R.steps_le s hs
        exact ih _ (by omega) (by omega)
      rw [steps]
    have eq := equal (n-b) (by omega)
    rwa [Nat.add_sub_of_le hn] at eq

theorem settled_iff : Settled R a T ↔ R.AtStart T a := by
  constructor
  · exact fun h f g hf hg n hn _ => h f g hf hg n hn
  intro h f g hf hg n hn
  exact lock hf hg (by omega : a ≤ a+T) (fun _ hi => h _ _ hf hg _ (by omega) (by omega)) hn

theorem Settled.before (h : Settled R b T) (hab : a ≤ b) {t : Nat} (ht : b+T ≤ a+t) :
    Settled R a t := fun f g hf hg n hn =>
  h f g (hf.later hab) (hg.later hab) n (by omega)

/-- Each observed bit at a is correct from the local settling time on. -/
theorem Settled.bit (h : Settled R a T) (table : Nat → Nat) (truth : Bool) {t : Nat}
    (ht : T ≤ t) : Bit R table truth a t := by
  have left : R.Legal a (R.leftPlay table a) := R.seeded_legal _ _
  have right : R.Legal a (R.rightPlay table a) := R.seeded_legal _ _
  unfold Bit
  split
  · rw [h _ _ left (R.true_legal _) _ (by omega : a+T ≤ a+t)]
  rw [h _ _ left right _ (by omega : a+T ≤ a+t)]

/-- A local bound at the far edge of the observation window suffices. -/
theorem pass_of_end (h : Settled R (a+2*P) T) (table : Nat → Nat) (truth : Bool) :
    Pass R table truth P a (T+2*P) := by
  intro b _ hb
  have hb' := h.before (Nat.le_of_lt hb) (by omega : a+2*P+T ≤ b+(T+2*P))
  exact hb'.bit table truth (Nat.le_refl _)

/-- A finite window of successful comparisons certifies the entire tail
at its first start. -/
theorem settled_of_pass (plan : R.Plan H P table) (pass : Pass R table truth P a T) :
    Settled R a (T+2*P) := by
  intro f g hf hg n hn
  have eq {f} (hf : R.Legal a f) : f n = R.value n := by
    obtain ⟨b,hb,size,hit⟩ := plan.capture hf (R.true_legal a) T
    apply lock hf (R.true_legal a) (by omega : a ≤ b+T) _ (by omega)
    intro i hi
    have hi' := Nat.lt_of_lt_of_le hi plan.large
    obtain ⟨target,both⟩ := hit i hi'
    obtain ⟨left,right⟩ := both (b+i+T) (by omega)
    have read := (pass (b+i) (by omega) (by omega)).mp (left.trans target.symm)
    rw [show b+T+i=b+i+T by omega]
    rw [right,ite_self] at read
    exact target.symm.trans read.symm
  exact (eq hf).trans (eq hg).symm

theorem pointwise_iff_windows (plan : R.Plan H P table) (truth : Bool) :
    Pointwise R ↔ ∀ a, ∃ T, Pass R table truth P a T := by
  constructor
  · intro h a
    obtain ⟨T,hT⟩ := h (a+2*P)
    exact ⟨_,pass_of_end hT table truth⟩
  intro h a
  obtain ⟨_,pass⟩ := h a
  exact ⟨_,settled_of_pass plan pass⟩

theorem pointwise_iff_late (plan : R.Plan H P table) (truth : Bool) :
    Pointwise R ↔ ∀ A, ∃ a T, A ≤ a ∧ Pass R table truth P a T := by
  constructor
  · intro h A
    obtain ⟨T,pass⟩ := (pointwise_iff_windows plan truth).mp h A
    exact ⟨A,T,Nat.le_refl _,pass⟩
  intro h A
  obtain ⟨a,T,ha,pass⟩ := h A
  exact ⟨a+(T+2*P),(settled_of_pass plan pass).before ha (by omega)⟩

theorem pointwise_iff_eventual (plan : R.Plan H P table) (truth : Bool) :
    Pointwise R ↔ ∀ a, ∃ t, ∀ T, t ≤ T → Bit R table truth a T := by
  constructor
  · intro h a
    obtain ⟨t,ht⟩ := h a
    exact ⟨t,fun _ => ht.bit table truth⟩
  intro h
  have finite (n : Nat) : ∃ t, ∀ a < n, ∀ T, t ≤ T → Bit R table truth a T := by
    induction n with
    | zero => exact ⟨0,fun a ha => False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,ht⟩ := h n
      refine ⟨s+t,?_⟩
      intro a ha T large
      by_cases e : a=n
      · rw [e]; exact ht _ (by omega)
      exact hs a (by omega) _ (by omega)
  apply (pointwise_iff_windows plan truth).mpr
  intro a
  obtain ⟨t,ht⟩ := finite (a+2*P)
  exact ⟨t,fun b _ hb => ht b hb _ (Nat.le_refl _)⟩

/-- Bounded gaps in the set of successful windows, with all witness
delays bounded by C. The initial segment before A can be arbitrary. -/
def Frequent (R : Rules) (table : Nat → Nat) (truth : Bool) (P A N C : Nat) : Prop :=
  ∀ a, A ≤ a → ∃ b, a ≤ b ∧ b ≤ a+N ∧ ∃ T ≤ C, Pass R table truth P b T

theorem bound_of_frequent (plan : R.Plan H P table)
    (h : Frequent R table truth P A N C) : R.PaperBound (A+N+C+2*P) := by
  obtain ⟨i,he,_⟩ := plan.covers 0 _ _ (R.true_legal _) (R.true_legal _) _ _ (R.true_legal 0)
  have := plan.large
  refine ⟨by omega,?_⟩
  intro a
  obtain ⟨b,hb,hi,T,hT,pass⟩ := h (a+A) (by omega)
  exact settled_iff.mp ((settled_of_pass plan pass).before (by omega : a ≤ b) (by omega))

theorem uniform_iff_frequent (plan : R.Plan H P table) (truth : Bool) :
    (∃ c, R.PaperBound c) ↔ ∃ A N C, Frequent R table truth P A N C := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨0,0,c,?_⟩
    intro a _
    refine ⟨a,by omega,by omega,c,Nat.le_refl _,?_⟩
    intro b _ _
    exact (settled_iff.mpr (hc.2 b)).bit table truth (Nat.le_refl _)
  rintro ⟨_,_,_,h⟩
  exact ⟨_,bound_of_frequent plan h⟩

/-- A rectangle of window starts and delays all failing the local test. -/
def Rectangle (R : Rules) (table : Nat → Nat) (truth : Bool) (P a N C : Nat) : Prop :=
  ∀ b, a ≤ b → b ≤ a+N → ∀ T ≤ C,
    ∃ x, b ≤ x ∧ x < b+2*P ∧ ¬ Bit R table truth x T

theorem no_uniform_iff_rectangles (plan : R.Plan H P table) (truth : Bool) :
    (¬ ∃ c, R.PaperBound c) ↔ ∀ A N C, ∃ a, A ≤ a ∧ Rectangle R table truth P a N C := by
  constructor
  · intro no A N C
    have rare : ¬ Frequent R table truth P A N C := fun h => no ⟨_,bound_of_frequent plan h⟩
    obtain ⟨a,bad⟩ := Classical.not_forall.mp rare
    obtain ⟨ha,h⟩ := Classical.not_imp.mp bad
    refine ⟨a,ha,?_⟩
    intro b hlo hhi T ht
    have fail : ¬ Pass R table truth P b T := fun p => h ⟨b,hlo,hhi,T,ht,p⟩
    obtain ⟨x,f⟩ := Classical.not_forall.mp fail
    obtain ⟨lo,g⟩ := Classical.not_imp.mp f
    obtain ⟨hi,e⟩ := Classical.not_imp.mp g
    exact ⟨x,lo,hi,e⟩
  rintro h ⟨c,hc⟩
  obtain ⟨a,_,rect⟩ := h 0 0 c
  obtain ⟨x,_,_,bad⟩ := rect a (by omega) (by omega) c (Nat.le_refl _)
  exact bad ((settled_iff.mpr (hc.2 x)).bit table truth (Nat.le_refl _))

/-- The effective table is shared by all three pointwise tests and the
uniform criterion. -/
theorem generated_pointwise (R : Rules) (truth : Bool) :
    Pointwise R ↔ ∀ a, ∃ t, ∀ T, t ≤ T → Bit R (R.generateTable R.w) truth a T :=
  pointwise_iff_eventual (R.generateTable_ok (Nat.le_refl _)) truth

end IMark.Driven.Rules.ProbeWindows
