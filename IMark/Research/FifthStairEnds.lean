import IMark.Research.FifthStairModel
import IMark.Research.WaitProductWindow

/-!
# Legal seeds and absolute deadlines for the single-divisor staircases

With first update n, the starting heap is n-v. The memory after
y+v-n updates therefore contains the window beginning at heap y.
For a lower bound we need two legal memories still distinct in the
window beginning at y-1. Its first differing coordinate is immaterial.
-/

namespace IMark.Driven.Fifth.Stair

/-- The incoming memory covers [n-v,n), the final one covers [y,y+v)
when n ≤ y+v. -/
def Until (t : Kind) (k n y : Nat) (x : Raw t) : Raw t :=
  steps (stream t k) n (y+v t-n) x

/-- At starts at least v, both subtraction moves are available. -/
def SmallSeed (t : Kind) (x : Raw t) : Prop :=
  ∀ i : Fin 4, i.val < v t → (game t 0).atDigit x i.val ≤ 2

instance (t : Kind) (x : Raw t) : Decidable (SmallSeed t x) := by
  unfold SmallSeed
  infer_instance

/-- During the initial window starting at zero, only the smaller
subtraction can be available. -/
def OpeningSeed (t : Kind) (x : Raw t) : Prop :=
  ∀ i : Fin 4, i.val < v t →
    (game t 0).atDigit x i.val ≤ (if u t ≤ i.val then 1 else 0)

instance (t : Kind) (x : Raw t) : Decidable (OpeningSeed t x) := by
  unfold OpeningSeed
  infer_instance

variable {t : Kind} {k n y : Nat} {F : Nat → Nat} {x z : Raw t}

private theorem small_ok {a : Nat} (ha : v t ≤ a) (hx : SmallSeed t x) :
    Joint.seedOK (game t k) a x = true := by
  apply (Joint.seedOK_iff _ _).mpr
  intro i hi
  change i < v t at hi
  have hw := bounds t
  have digit : (game t k).atDigit x i ≤ 2 := hx ⟨i,by omega⟩ hi
  rw [(game t k).all_moves (show v t ≤ a+i by omega), List.length_append, List.length_map]
  exact Nat.le_trans digit (Nat.le_add_right 2 _)

private theorem opening_ok (hx : OpeningSeed t x) :
    Joint.seedOK (game t k) 0 x = true := by
  apply (Joint.seedOK_iff _ _).mpr
  intro i hi
  change i < v t at hi
  have hw := bounds t
  have digit : (game t k).atDigit x i ≤ (if u t ≤ i then 1 else 0) :=
    hx ⟨i,by omega⟩ hi
  apply Nat.le_trans digit
  rw [Nat.zero_add]
  by_cases available : u t ≤ i
  · simp [Rules.moves, game, available, show 0 < u t by omega, show ¬ v t ≤ i by omega]
  · simp [available]

theorem deadline_le (ex : (game t k).ExactWait F) (hn : v t ≤ n) (hy : n ≤ y)
    (const : ∀ x z, Until t k n y x = Until t k n y z) :
    n-v t+F (n-v t) ≤ y := by
  have h : (game t k).Waits (n-v t) (y+v t-n) := by
    rw [Joint.waits_iff_merges, Joint.merges_iff]
    refine ⟨show v t ≤ y+v t-n by omega, ?_⟩
    intro x z _ _
    rw [show n-v t+(game t k).w=n from Nat.sub_add_cancel hn]
    exact const x z
  have := (ex (n-v t)).2 _ h
  omega

private theorem legal_ge (ex : (game t k).ExactWait F) (hn : v t ≤ n) (hy : n ≤ y)
    (hx : Joint.seedOK (game t k) (n-v t) x = true)
    (hz : Joint.seedOK (game t k) (n-v t) z = true)
    (diff : Until t k n (y-1) x ≠ Until t k n (y-1) z) :
    y ≤ n-v t+F (n-v t) := by
  have hw : v t ≤ F (n-v t) := (ex (n-v t)).1.1
  rcases Nat.eq_or_lt_of_le hy with e|late
  · omega
  apply Nat.le_of_not_gt
  intro early
  have h : (game t k).Waits (n-v t) (y-1+v t-n) :=
    (ex (n-v t)).1.later (by omega)
  rw [Joint.waits_iff_merges, Joint.merges_iff] at h
  have same := h.2 x z hx hz
  rw [show n-v t+(game t k).w=n from Nat.sub_add_cancel hn] at same
  exact diff same

theorem deadline_ge (ex : (game t k).ExactWait F) (hn : 2*v t ≤ n) (hy : n ≤ y)
    (hx : SmallSeed t x) (hz : SmallSeed t z)
    (diff : Until t k n (y-1) x ≠ Until t k n (y-1) z) :
    y ≤ n-v t+F (n-v t) :=
  legal_ge ex (by omega) hy (small_ok (by omega) hx) (small_ok (by omega) hz) diff

theorem opening_ge (ex : (game t k).ExactWait F) (hy : v t ≤ y)
    (hx : OpeningSeed t x) (hz : OpeningSeed t z)
    (diff : Until t k (v t) (y-1) x ≠ Until t k (v t) (y-1) z) :
    y ≤ F 0 := by
  have h := legal_ge (x := x) (z := z) ex (Nat.le_refl _) hy
  rw [Nat.sub_self, Nat.zero_add] at h
  exact h (opening_ok hx) (opening_ok hz) diff

end IMark.Driven.Fifth.Stair
