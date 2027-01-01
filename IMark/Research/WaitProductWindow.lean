import IMark.Research.WaitReader

/-!
# Exact legal-memory test for the waiting predicate

The input transformation starts at a+w, after the guessed window. Its
length is c, so its final memory is the window starting at a+c. This
test compares legal guesses with a single legal all-zero memory.
-/

namespace IMark.Driven.Joint

variable (R : Rules) {a c : Nat} {f : Nat → Nat}

def seedOK (a : Nat) (x : Fin R.memories) : Bool :=
  (List.finRange R.w).all fun i =>
    decide (R.atDigit x i.val ≤ (R.moves (a+i.val)).length)

theorem seedOK_iff (x : Fin R.memories) :
    seedOK R a x = true ↔ ∀ i < R.w, R.atDigit x i ≤ (R.moves (a+i)).length := by
  simp only [seedOK,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.isLt⟩

def zeroSeed : Fin R.memories := R.frame 0 (fun _ => 0)

theorem zeroSeed_legal (a : Nat) : seedOK R a (zeroSeed R) = true := by
  apply (seedOK_iff R _).mpr
  intro i hi
  have digits : R.Matches 0 (fun _ => 0) (zeroSeed R) :=
    R.frame_matches (fun _ _ => R.radix_pos)
  rw [digits _ hi]
  exact Nat.zero_le _

theorem frame_legal (hf : R.Legal a f) : seedOK R a (R.frame a f) = true := by
  apply (seedOK_iff R _).mpr
  intro i hi
  have digits : R.Matches a f (R.frame a f) :=
    R.frame_matches (fun _ => R.digit_lt hf)
  rw [digits _ hi]
  exact hf.2 _ (by omega) (by omega)

theorem realize_legal {x : Fin R.memories} (hx : seedOK R a x = true) :
    ∃ f, R.Legal a f ∧ R.Matches a f x := by
  obtain ⟨f,hf,_,digits⟩ := R.realize a x
  refine ⟨f,⟨hf,?_⟩,digits⟩
  intro m lo hi
  have h := (seedOK_iff R x).mp hx (m-a) (by omega)
  rwa [digits _ (by omega),Nat.add_sub_of_le lo] at h

def merges (a : Nat) (U : Endo R.memories) : Bool :=
  (List.finRange R.memories).all fun x => !seedOK R a x || U x == U (zeroSeed R)

theorem merges_iff (U : Endo R.memories) :
    merges R a U = true ↔ ∀ x y, seedOK R a x = true → seedOK R a y = true → U x = U y := by
  simp only [merges,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro h x y hx hy
    exact ((h x).resolve_left (by simp [hx])).trans
      ((h y).resolve_left (by simp [hy])).symm
  intro h x
  cases e : seedOK R a x with
  | false => exact .inl rfl
  | true => exact .inr (h x _ e (zeroSeed_legal R a))

/-- The paper's exact bound for this start, without adding a full
window to legalize arbitrary memories. -/
theorem waits_iff_merges :
    R.Waits a c ↔ R.w ≤ c ∧ merges R a (steps R.update (a+R.w) c) = true := by
  rw [merges_iff]
  have hw := R.positive
  cases c with
  | zero => simp [Rules.Waits,Nat.not_le_of_gt hw]
  | succ t =>
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      intro x y hx hy
      obtain ⟨f,hf,dx⟩ := realize_legal R hx
      obtain ⟨g,hg,dy⟩ := realize_legal R hy
      rw [R.steps_frame hf.1 (fun _ => R.digit_lt hf) dx,
          R.steps_frame hg.1 (fun _ => R.digit_lt hg) dy]
      apply R.encode_eq
      intro i hi
      exact h.2 f g hf hg _ (by omega) (by omega)
    rintro ⟨h,eq⟩
    refine ⟨h,?_⟩
    intro f g hf hg m lo hi
    have e := eq _ _ (frame_legal R hf) (frame_legal R hg)
    rw [R.steps_frame hf.1 (fun _ => R.digit_lt hf) (R.frame_matches fun _ => R.digit_lt hf),
        R.steps_frame hg.1 (fun _ => R.digit_lt hg) (R.frame_matches fun _ => R.digit_lt hg)] at e
    have dx : R.Matches (a+t+1) f (R.frame (a+t+1) f) :=
      R.frame_matches (fun _ hm => R.digit_lt hf (by omega))
    have dy : R.Matches (a+t+1) g (R.frame (a+t+1) g) :=
      R.frame_matches (fun _ hm => R.digit_lt hg (by omega))
    rw [e] at dx
    let i := m-(a+t+1)
    have small : i < R.w := by unfold i; omega
    have same := (dx i small).symm.trans (dy i small)
    rwa [show a+t+1+i=m by unfold i;omega] at same

end IMark.Driven.Joint
