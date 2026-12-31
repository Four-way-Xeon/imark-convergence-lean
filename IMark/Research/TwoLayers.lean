import IMark.Research.HighBounds

/-!
# An exact two-layer reduction for the two stars

For each of the two games it suffices to test the two complementary
constant windows at levels zero and one. Shifts and overheads are explicit.
-/

namespace IMark.Long.Rank

variable {u v a b c j m : Nat} {f : Nat → Nat}

/-- A full mex trajectory may start at arbitrary, even illegal, values. -/
theorem follows_of_low (g : Star u v) (hf : Follows u v a f) (hab : a + v ≤ b)
    (h : ∀ n, b ≤ n → value u v n < 2 → f n = value u v n)
    (hm : b + High.delay u ≤ m) : f m = value u v m := by
  apply High.close (P := fun n => f n = value u v n) g _ hm
  intro n hn hstep
  rcases hstep with hl | ⟨hx, hy⟩
  · exact h n hn hl
  rw [hf n (by omega), real_follows g.pos.1 g.pos.2 a n (by omega), hx, hy]

theorem bound_of_low (g : Star u v) (hbc : v ≤ b+c)
    (h₀ : Sync u v b (block u v 0)) (h₁ : Sync u v c (block u v 1)) :
    PaperBound u v (b + c + High.delay u) := by
  refine ⟨by omega, ?_⟩
  intro a f t hf ht n hn _
  have merge {s : Nat → Nat} (hs : Follows u v a s) : s n = value u v n :=
    follows_of_low (b := a + (b+c)) g hs (by omega)
      (fun _ h he => low_coverage g.pos.1 g.pos.2 h₀ h₁ hs h he) (by omega)
  exact (merge hf.1).trans (merge ht.1).symm

theorem bound_iff_low (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
      (∃ b, Sync u v b (block u v 0)) ∧ (∃ c, Sync u v c (block u v 1)) := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨⟨_, to_layer g.pos.1 g.pos.2 h 0⟩, ⟨_, to_layer g.pos.1 g.pos.2 h 1⟩⟩
  · rintro ⟨⟨b, h₀⟩, ⟨c, h₁⟩⟩
    have h₀' : Sync u v (b+v) (block u v 0) :=
      fun a p q hp hq m hm => h₀ a p q hp hq m (by omega)
    exact ⟨_, bound_of_low g (by omega) h₀' h₁⟩

def LowTests (u v c : Nat) : Prop :=
  ∀ j, j < 2 → ∀ a m, a + c ≤ m →
    play u v a (block u v j) false m = play u v a (block u v j) true m

theorem lowTests_of_bound (g : Star u v) (h : PaperBound u v c) :
    LowTests u v (2*v+c) :=
  fun j hj => tests_of_bound g h j (by omega)

theorem bound_of_lowTests (g : Star u v) (hc : v ≤ c) (h : LowTests u v c) :
    PaperBound u v (2 * (c + shift u) + High.delay u) := by
  have sync (j) (hj : j < 2) : Sync u v (c + shift u) (block u v j) := by
    intro a p q hp hq n hn
    apply Classical.byContradiction
    intro ne
    obtain ⟨b, _, hb, diff⟩ := extreme_witness g hp hq (by omega) ne
    exact diff (h j hj b n (by omega))
  rw [Nat.two_mul]
  exact bound_of_low g (by omega) (sync 0 (by decide)) (sync 1 (by decide))

theorem bound_iff_lowTests (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ c, LowTests u v c := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_, lowTests_of_bound g h⟩
  · rintro ⟨c,h⟩
    have h' : LowTests u v (v+c) := fun j hj a m hm => h j hj a m (by omega)
    exact ⟨_, bound_of_lowTests g (by omega) h'⟩

end IMark.Long.Rank
