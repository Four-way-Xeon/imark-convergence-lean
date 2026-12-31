import IMark.PairSync

/-! Sharp pairwise bounds with and without the paper's seed restriction. -/

namespace IMark.Pair

def PaperBound (c : Nat) : Prop :=
  2 ≤ c ∧ ∀ a f g, Legal a f → Legal a g →
    ∀ m, a + c ≤ m → m < a + c + 2 → f m = g m

/-- Exact rolling pair at heaps a+j and a+j+1. -/
private def window (a x y : Nat) : Nat → Nat × Nat
  | 0 => (x, y)
  | j + 1 =>
    let p := window a x y j
    (p.2, mex (p.2 :: p.1 :: options (a + j + 2)))

def guess (a x y m : Nat) : Nat := (window a x y (m - a)).1

theorem guess_follows (a x y : Nat) : Follows a (guess a x y) := by
  intro m h
  let j := m - (a + 2)
  have he : m = a + j + 2 := by unfold j; omega
  unfold guess
  rw [show m - a = j + 2 by omega, show m - 1 - a = j + 1 by omega,
    show m - 2 - a = j by omega, he]
  rfl

/-- These are genuine legal seeds. Offset 20 from heap one is heap 21. -/
theorem witness : Legal 1 (guess 1 0 0) ∧ Legal 1 value ∧
    guess 1 0 0 21 = 3 ∧ value 21 = 2 := by
  refine ⟨⟨guess_follows 1 0 0, ?_⟩, ⟨real_follows _, ?_⟩, ?_⟩ <;> decide +kernel

theorem sharp : PaperBound 21 ∧ ∀ c, PaperBound c → 21 ≤ c := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro a f g hf hg m hm _
    exact (bound hf hm).trans (bound hg hm).symm
  · intro c h
    obtain ⟨hf, hg, hx, hy⟩ := witness
    have he := h.2 _ _ _ hf hg
    by_cases hc : 21 ≤ c
    · exact hc
    have hbad := hf.1.tail hg.1 (b := 1 + c) (m := 21) (by omega)
      (he _ (by omega) (by omega)) (he _ (by omega) (by omega)) (by omega)
    omega

/-- At heap zero a seed of 1 is illegal. If such seeds are permitted,
the sharp uniform bound increases by one. -/
theorem unrestricted :
    (∀ a f, Follows a f → ∀ m, a + 22 ≤ m → f m = value m) ∧
    Follows 0 (guess 0 1 1) ∧ guess 0 1 1 21 ≠ value 21 := by
  refine ⟨?_, guess_follows 0 1 1, by decide +kernel⟩
  intro a f hf m hm
  have hf' : Follows (a + 1) f := fun j hj => hf j (by omega)
  exact positive_start hf' (by omega) (by omega)

end IMark.Pair
