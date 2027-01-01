import IMark.Research.WaitReader

/-!
# Local deadlines with the precise legal-seed convention

A deadline can only move to the right when the start increases.
This statement does not require the division inputs to be automatic.
-/

namespace IMark.Driven

namespace Joint

theorem least {P : Nat → Prop} (h : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → x≤y := by
  obtain ⟨x,ok⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases smaller : ∃ y, y<x ∧ P y
    · obtain ⟨y,lt,g⟩ := smaller
      exact ih y lt g
    exact ⟨x,ok,fun y hy => Nat.le_of_not_gt (fun lt => smaller ⟨y,lt,hy⟩)⟩

end Joint

namespace Rules

variable {R : Rules} {a b c d n : Nat} {f g F H : Nat → Nat}

theorem Waits.tail (h : R.Waits a c) (hf : R.Legal a f) (hg : R.Legal a g)
    (hn : a+c≤n) : f n=g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : n<a+c+R.w
    · exact h.2 f g hf hg _ hn early
    rw [hf.1 _ (by omega),hg.1 _ (by omega)]
    have eq : R.S.map (fun s => f (n-s))=R.S.map (fun s => g (n-s)) := by
      apply List.map_congr_left
      intro s m
      obtain ⟨_,_⟩ := R.steps_le s m
      exact ih _ (by omega) (by omega)
    rw [eq]

theorem Waits.later (h : R.Waits a c) (e : c≤d) : R.Waits a d :=
  ⟨Nat.le_trans h.1 e,fun _ _ hf hg _ hn _ => h.tail hf hg (by omega)⟩

theorem Waits.earlier (h : R.Waits b c) (ab : a≤b) : R.Waits a (b-a+c) := by
  have small := h.1
  have shift {f : Nat → Nat} (hf : R.Legal a f) : R.Legal b f := by
    refine ⟨fun i hi => hf.1 i (by omega),?_⟩
    intro i hi _
    by_cases first : i<a+R.w
    · exact hf.2 i (by omega) first
    exact R.follows_le hf.1 (by omega)
  exact ⟨by omega,fun _ _ hf hg _ hn _ => h.tail (shift hf) (shift hg) (by omega)⟩

theorem leastWait_iff :
    R.LeastWait a c ↔ R.Waits a c ∧ (c=0 ∨ ¬R.Waits a (c-1)) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    by_cases z : c=0
    · exact .inl z
    exact .inr (fun yes => by have := h.2 _ yes;omega)
  rintro ⟨ok,prev⟩
  refine ⟨ok,?_⟩
  intro d hd
  by_cases lt : d<c
  · exact False.elim ((prev.resolve_left (by omega)) (hd.later (by omega)))
  omega

theorem LeastWait.unique (h : R.LeastWait a c) (j : R.LeastWait a d) : c=d :=
  Nat.le_antisymm (h.2 d j.1) (j.2 c h.1)

theorem ExactWait.unique (h : R.ExactWait F) (j : R.ExactWait H) : F=H :=
  funext (fun a => (h a).unique (j a))

theorem ExactWait.mono (h : R.ExactWait F) (le : a≤b) : a+F a≤b+F b := by
  have := (h a).2 _ ((h b).1.earlier le)
  omega

theorem ExactWait.one (h : R.ExactWait F) (a : Nat) : F a≤F (a+1)+1 := by
  have := h.mono (by omega : a≤a+1)
  omega

theorem ExactWait.bound (h : R.ExactWait F) : R.PaperBound c ↔ ∀ a, F a≤c := by
  constructor
  · exact fun ok a => (h a).2 _ ⟨ok.1,ok.2 a⟩
  intro ok
  exact ⟨Nat.le_trans (h 0).1.1 (ok 0),fun a => ((h a).1.later (ok a)).2⟩

theorem pointwise_iff_exact (R : Rules) : R.Pointwise ↔ ∃ F, R.ExactWait F := by
  constructor
  · intro pw
    have each (a : Nat) : ∃ c, R.Waits a c := by
      obtain ⟨t,reset⟩ := R.settles_iff.mpr pw (a+R.w) (by have := R.positive;omega)
      exact ⟨max R.w t,Nat.le_max_left _ _,fun _ _ hf hg _ hm _ => R.agreement hf hg reset hm⟩
    exact Classical.axiomOfChoice (fun a => (Joint.least (each a) : ∃ c, R.LeastWait a c))
  rintro ⟨F,h⟩ a _ _ hf hg
  exact ⟨a+F a,fun _ le => (h a).1.tail hf hg le⟩

theorem ExactWait.synchronized {base : Nat} (h : R.ExactWait F)
    (reg : Joint.Regular base R.LeastWait) : Joint.Synchronized base F := by
  have eq : R.LeastWait=(fun a c => F a=c) := by
    funext a c
    exact propext ⟨fun l => (h a).unique l,fun e => e ▸ h a⟩
  unfold Joint.Synchronized
  rwa [← eq]

end Rules

end IMark.Driven
