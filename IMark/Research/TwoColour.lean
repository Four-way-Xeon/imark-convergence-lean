import IMark.Research.ComplexityDriverProof

/-!
# Two extremal seeds for bipartite subtraction rules

For a two-colouring switched by every subtraction, the Boolean
recurrence reverses implication from each predecessor. Swapping
the order at alternate colours gives two extremal histories. This
works for every genuine division stream, with no regularity assumption.
-/

namespace IMark.Driven.Rules

variable {R : Rules} {χ : Nat → Bool} {a n t : Nat} {f g : Nat → Nat}

/-- Every allowed subtraction goes to the opposite colour. -/
def Switch (R : Rules) (χ : Nat → Bool) : Prop :=
  ∀ n, R.w ≤ n → ∀ s ∈ R.S, χ (n-s) = !χ n

/-- Fill one colour with zeros and the other with ones. -/
def extreme (R : Rules) (χ : Nat → Bool) (a : Nat) (b : Bool) :=
  R.raw a (fun n => if χ n = b then 0 else 1)

theorem extreme_legal (χ : Nat → Bool) (ha : R.w ≤ a) (b : Bool) :
    R.Legal a (R.extreme χ a b) := by
  refine ⟨R.raw_follows a _,?_⟩
  intro n hn hh
  have := List.length_pos_of_mem R.largest
  rw [extreme,R.raw_seed _ hh,R.all_moves (by omega),List.length_append,List.length_map]
  split <;> omega

private theorem reverse_at_zero (hf : R.Follows a f) (hg : R.Follows a g)
    (hn : a+R.w ≤ n) (h : ∀ s ∈ R.S, g (n-s) = 0 → f (n-s) = 0) (hz : f n = 0) :
    g n = 0 := by
  rw [hf n hn,mex_eq_zero_iff] at hz
  rw [hg n hn,mex_eq_zero_iff]
  intro hit
  rcases List.mem_append.mp hit with hs|hd
  · obtain ⟨s,hs,he⟩ := List.mem_map.mp hs
    exact hz (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,h s hs he⟩))
  exact hz (List.mem_append_right _ hd)

theorem Switch.extremal (hχ : R.Switch χ) (hf : R.Follows a f)
    (b : Bool) (hn : a ≤ n) :
    (χ n = b → f n = 0 → R.extreme χ a b n = 0) ∧
    (χ n ≠ b → R.extreme χ a b n = 0 → f n = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n < a+R.w
    · rw [extreme,R.raw_seed _ hs]
      split <;> simp_all
    have he : R.Follows a (R.extreme χ a b) := R.raw_follows _ _
    constructor
    · intro eq
      apply reverse_at_zero hf he (by omega)
      intro s sm
      obtain ⟨_,_⟩ := R.steps_le s sm
      apply (ih (n-s) (by omega) (by omega)).2
      rw [hχ n (by omega) s sm,eq]
      cases b <;> decide
    · intro ne
      apply reverse_at_zero he hf (by omega)
      intro s sm
      obtain ⟨_,_⟩ := R.steps_le s sm
      apply (ih (n-s) (by omega) (by omega)).1
      rw [hχ n (by omega) s sm]
      cases hn : χ n <;> cases b <;> simp_all

/-- No slack in the observation time. It is enough to compare
the two complementary seeds, even against unrestricted histories. -/
theorem Switch.test (hχ : R.Switch χ) (ha : R.w ≤ a) (hn : a ≤ n) :
    (∀ f g, R.Legal a f → R.Legal a g → (f n = 0 ↔ g n = 0)) ↔
      (R.extreme χ a false n = 0 ↔ R.extreme χ a true n = 0) := by
  constructor
  · exact fun h => h _ _ (extreme_legal χ ha false) (extreme_legal χ ha true)
  · intro same f g hf hg
    have mid (p : Nat → Nat) (h : R.Follows a p) :
        p n = 0 ↔ R.extreme χ a false n = 0 := by
      have a₀ := hχ.extremal h false hn
      have a₁ := hχ.extremal h true hn
      cases eq : χ n <;> simp only [eq] at a₀ a₁ <;> grind
    exact (mid f hf.1).trans (mid g hg.1).symm

theorem zero_tail (hf : R.Follows a f) (hg : R.Follows a g) (ht : a ≤ t)
    (win : ∀ n, t ≤ n → n < t+R.w → (f n = 0 ↔ g n = 0))
    (hn : t ≤ n) : f n = 0 ↔ g n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hw : n < t+R.w
    · exact win n hn hw
    constructor
    · apply reverse_at_zero hf hg (by omega)
      intro s hs
      obtain ⟨_,_⟩ := R.steps_le s hs
      exact (ih (n-s) (by omega) (by omega)).mpr
    · apply reverse_at_zero hg hf (by omega)
      intro s hs
      obtain ⟨_,_⟩ := R.steps_le s hs
      exact (ih (n-s) (by omega) (by omega)).mp

end IMark.Driven.Rules
