import IMark.Research.SevenUpper
import IMark.Research.Tracks

/-!
# Exact paper bounds at sum seven

The lower witnesses use an all-zero seed and the true game. The finite
prefixes are checked against the full mex recurrence; the final values
are nonzero on both sides and cannot be distinguished by a zero-bit test.
-/

namespace IMark.Long.Seven

variable {u v a m c z w : Nat} {real trial : Array Nat}

private def get (xs : Array Nat) (i : Nat) := xs[i]?.getD 0

private def witnessOK (u v a m z w : Nat) (real trial : Array Nat) : Bool :=
  let x := get real
  let y := fun n => get trial (n-a)
  (List.range (m+1)).all (fun i => x i == mex ((moves u v i).map x)) &&
  (List.range (m-a+1)).all (fun i =>
    let n := a+i
    y n == if i < v then 0 else
      mex (y (n-v) :: y (n-u) :: (divisions [2,3] n).map x)) &&
  y m == z && x m == w

private theorem checked (hu : 0 < u) (hv : u < v) (ha : a ≤ m)
    (hc : witnessOK u v a m z w real trial = true) :
    guess u v a 0 m = z ∧ value u v m = w := by
  simp only [witnessOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, hz⟩, hw⟩ := hc
  have ht (n : Nat) (h : n ≤ m) : value u v n = get real n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [value_eq, h₁ n (by omega)]
      apply congrArg mex
      apply List.map_congr_left
      intro q hq
      exact ih q (smaller hq) (by have := smaller hq; omega)
  have hg (n : Nat) (hl : a ≤ n) (hr : n ≤ m) :
      guess u v a 0 n = get trial (n-a) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hs := h₂ (n-a) (by omega)
      rw [Nat.add_sub_of_le hl] at hs
      rw [guess, hs]
      by_cases h : n < a+v
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [ite_eq_left (by omega), ite_eq_right (by omega),
        ih (n-v) (by omega) (by omega) (by omega), ih (n-u) (by omega) (by omega) (by omega)]
      have he : divValues u v n = (divisions [2,3] n).map (get real) := by
        unfold divValues
        apply List.map_congr_left
        intro q hq
        obtain ⟨d, _, hd, hn, _, rfl⟩ := mem_divisions.mp hq
        exact ht _ (Nat.le_trans (Nat.div_le_self _ _) hr)
      rw [he]
  exact ⟨(hg m ha (by omega)).trans hz, (ht m (by omega)).trans hw⟩

private theorem lower (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hd : guess u v a 0 m ≠ value u v m) (hc : PaperBound u v c) : m < a+c := by
  apply Nat.lt_of_not_le
  intro h
  exact hd (hc.tail hu hv (guess_legal hu hv ha (by decide : 0 ≤ 1))
    (Tracks.real_legal hu hv a) h)

private def true16 : Array Nat :=
  #[0,1,0,2,1,0,1,0,2,0,2,1,0,1,3,1,0,2,3,0,1,2,3,0,1,2,0,1,0,1,
    0,1,2,0,1,0,1,0,1,2,0,1,0,1,0,3,1,0,2,0,1,0,2,1,0,1,2,1,0,2,
    3,0,3,0,1,0,1,2,0,1,2,1,0,1,2,0,3,0,1,0,1,2,0,1,2,1,0,3,1,0,
    1,0,2,0,2,1,0,1,3,1,0,2,3,0,1,2,3,0,2,1,0,1,0,1,0,2,1,0,1,0,
    1,0,2,3,0,1,2,1,0,2,1,0,3,0,1,0,2,1,0,1,0,1,0,2,1,0,2,3,1,0,
    2,1,0,1,2,1,0,2,1,0,3]

private def trial16 : Array Nat :=
  #[0,0,0,0,0,0,1,3,1,2,1,2,0,2,0,1,2,0,1,3,1,0,1,3,0,2,0,1,0,1,
    2,1,2,3,2,0,1,2,0,2,0,1,0,3,1,0,1,2,1,0,2,1,2,0,2,1,0,2,1,3,
    0,2,1,0,2,1,2,0,2,1,0,2]

theorem witness16 : guess 1 6 89 0 160 = 2 ∧ value 1 6 160 = 3 := by
  apply checked (real := true16) (trial := trial16) (by decide) (by decide)
    (by decide)
  decide +kernel

theorem sharp16 : PaperBound 1 6 72 ∧ ∀ c, PaperBound 1 6 c → 72 ≤ c := by
  refine ⟨upper16, ?_⟩
  intro c hc
  have hl := lower (u := 1) (v := 6) (a := 89) (m := 160) (by decide) (by decide)
    (by decide) (by rw [witness16.1, witness16.2]; decide) hc
  omega

private def true25 : Array Nat :=
  #[0,0,1,1,0,2,2,0,3,2,0,0,1,1,3,3,1,0,0,1,1,2,2,1,0,0,3,1,0,2,
    1,0,0,1,1,0,2,1,0,0,2,1,0,2,1,0,0,1,3,0,1,1,0,0,2,2,3,3,1,0,
    0,1,1,0,2,1,0,0,2,3,3,1,1,0,0,1,2,0,1,1,0,0,2,2,3,1,1,0,0,1,
    2]

private def trial25 : Array Nat :=
  #[0,0,0,0,0,1,1,2,2,3,0,0,1,1,0,3,1,0,0,2,1,3,2,1,0,2,1,1,0,3,
    1,0,0,1,1,2,2,3,0,0,3,1,0,3,1,0,2,1,0,2,1,0,0,2,1,3,2,1,0,0,
    1,3]

theorem witness25 : guess 2 5 29 0 90 = 3 ∧ value 2 5 90 = 2 := by
  apply checked (real := true25) (trial := trial25) (by decide) (by decide)
    (by decide)
  decide +kernel

theorem sharp25 : PaperBound 2 5 62 ∧ ∀ c, PaperBound 2 5 c → 62 ≤ c := by
  refine ⟨upper25, ?_⟩
  intro c hc
  have hl := lower (u := 2) (v := 5) (a := 29) (m := 90) (by decide) (by decide)
    (by decide) (by rw [witness25.1, witness25.2]; decide) hc
  omega

private def true34 : Array Nat :=
  #[0,0,1,1,2,2,0,0,0,3,1,1,1,0,2,0,2,1,1,1,0,2,0,2,3,1,1,0,0,0,
    2,1,1,3,0,0,0,1,2,1,2,0,0,0,1,1,1,2,0,0,0,3,2,1,2,0,3,0,1,1,
    1,2,0,0,0,1,1,1,2,0,2,0,1,1,3,2,0,0,0,1,1,1,2,0,2,0,1,1,3,2,
    0,0,0,3,1,1,2]

private def trial34 : Array Nat :=
  #[0,0,0,0,1,1,1,4,0,0,0,2,1,2,1,3,0,3,0,1,1,2,3,0,0,1,1,1,3,2,
    0,2,0,3,3,1,1,0,0,0,2,1,1,1,0,2,2,2,1,0,0,0,2,1,1,3]

theorem witness34 : guess 3 4 41 0 96 = 3 ∧ value 3 4 96 = 2 := by
  apply checked (real := true34) (trial := trial34) (by decide) (by decide)
    (by decide)
  decide +kernel

theorem sharp34 : PaperBound 3 4 56 ∧ ∀ c, PaperBound 3 4 c → 56 ≤ c := by
  refine ⟨upper34, ?_⟩
  intro c hc
  have hl := lower (u := 3) (v := 4) (a := 41) (m := 96) (by decide) (by decide)
    (by decide) (by rw [witness34.1, witness34.2]; decide) hc
  omega

end IMark.Long.Seven
