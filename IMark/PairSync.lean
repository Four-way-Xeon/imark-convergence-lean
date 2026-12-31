import IMark.PairFormula
import IMark.Certificate

/-!
# Synchronization for the two-subtraction game

Only the distinction between zero, one and other values is needed for
a reset to (0,1). From heap 36 onwards, these coded division options
repeat with period 18. The full Grundy values need not be periodic.
-/

namespace IMark.Pair

open Bits

variable {a b m n r : Nat} {f g : Nat → Nat}

def Follows (a : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, a + 2 ≤ m → f m = mex (f (m - 1) :: f (m - 2) :: options m)

theorem real_follows (a : Nat) : Follows a value := by
  intro m hm
  have h := value_eq m
  rwa [moves, ite_eq_right (by omega), ite_eq_right (by omega),
    List.map_cons, List.map_cons] at h

/-- Code of all division followers, retaining repetitions. -/
def letters (m : Nat) := (options m).map code

private theorem tail_code (hm : 12 ≤ m) : code (value m) = (m + 2) % 3 := by
  by_cases h : m = 12
  · subst m
    decide +kernel
  by_cases h3 : 3 ∣ m
  · have hr := high_range (by omega) h3
    unfold code
    split <;> try split
    all_goals omega
  · rw [low (by omega) h3]
    unfold code
    split <;> try split
    all_goals omega

theorem periodic (hm : 36 ≤ m) : letters (m + 18) = letters m := by
  unfold letters
  rw [options_eq _ (by omega), options_eq _ (by omega)]
  have h2 : 2 ∣ m + 18 ↔ 2 ∣ m := by omega
  have h3 : 3 ∣ m + 18 ↔ 3 ∣ m := by omega
  have e2 : code (value ((m + 18) / 2)) = code (value (m / 2)) := by
    rw [tail_code (by omega), tail_code (by omega)]
    omega
  have e3 : code (value ((m + 18) / 3)) = code (value (m / 3)) := by
    rw [tail_code (by omega), tail_code (by omega)]
    omega
  by_cases a2 : 2 ∣ m <;> by_cases a3 : 3 ∣ m <;> simp [h2, h3, a2, a3, e2, e3]

private def step (p : Nat × Nat) (xs : List Nat) : Nat × Nat :=
  let all := p.2 :: p.1 :: xs
  (p.2, if 0 ∈ all then (if 1 ∈ all then 2 else 1) else 0)

private theorem mem_code (v : Nat) (hv : v ≤ 1) (xs : List Nat) :
    v ∈ xs.map code ↔ v ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    have : x = v := by unfold code at he; grind
    rwa [← this]
  · exact fun h => ⟨v, h, by unfold code; grind⟩

private theorem step_spec (x y : Nat) (xs : List Nat) :
    step (code x, code y) (xs.map code) = (code y, code (mex (y :: x :: xs))) := by
  have h : code y :: code x :: xs.map code = (y :: x :: xs).map code := rfl
  simp only [step, h, mem_code 0 (by decide), mem_code 1 (by decide), code_mex]

/-- Consume r letters starting at b+2, from a coded pair at b and b+1. -/
def run (b : Nat) (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | j + 1 => step (run b p j) (letters (b + j + 2))

theorem run_eq (hf : Follows a f) (hab : a ≤ b) (r : Nat) :
    run b (code (f b), code (f (b + 1))) r =
      (code (f (b + r)), code (f (b + r + 1))) := by
  induction r with
  | zero => rfl
  | succ j ih =>
    rw [run, ih, letters, step_spec, Nat.add_succ]
    have he := hf (b + j + 2) (by omega)
    rw [show b + j + 2 - 1 = b + j + 1 by omega, Nat.add_sub_cancel] at he
    rw [← he]
    rfl

private theorem run_period (hb : 34 ≤ b) (p : Nat × Nat) (r : Nat) :
    run (b + 18) p r = run b p r := by
  induction r with
  | zero => rfl
  | succ j ih =>
    rw [run, run, ih, show b + 18 + j + 2 = b + j + 2 + 18 by omega,
      periodic (by omega)]

/-- Every possible coded initial pair is sent to the exact pair (0,1). -/
def Sync (b r : Nat) : Prop :=
  ∀ x y : Fin 3, run b (x.val, y.val) r = (0, 1)

theorem Sync.repeat (h : Sync b r) (hb : 34 ≤ b) (k : Nat) : Sync (b + 18 * k) r := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro x y
    rw [Nat.mul_succ, ← Nat.add_assoc, run_period (by omega)]
    exact ih x y

theorem Sync.agree (h : Sync b r) (hf : Follows a f) (hab : a ≤ b) :
    f (b + r) = 0 ∧ f (b + r + 1) = 1 := by
  have hc (v : Nat) : code v < 3 := by unfold code; grind
  have he := h ⟨_, hc (f b)⟩ ⟨_, hc (f (b + 1))⟩
  change run b (code (f b), code (f (b + 1))) r = _ at he
  rw [run_eq hf hab] at he
  simp only [Prod.mk.injEq, code] at he
  grind

/-- Agreement on two successive positions propagates forever. -/
theorem Follows.tail (hf : Follows a f) (hg : Follows a g) (hb : a ≤ b)
    (h0 : f b = g b) (h1 : f (b + 1) = g (b + 1)) (hm : b ≤ m) : f m = g m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : m = b
    · exact he.symm ▸ h0
    by_cases he' : m = b + 1
    · exact he'.symm ▸ h1
    rw [hf m (by omega), hg m (by omega), ih (m - 1) (by omega) (by omega),
      ih (m - 2) (by omega) (by omega)]

private theorem Sync.finish (h : Sync b r) (hf : Follows a f)
    (ha : a ≤ b) (hm : b + r ≤ m) : f m = value m := by
  have e := h.agree hf ha
  have t := h.agree (real_follows a) ha
  exact hf.tail (real_follows a) (by omega : a ≤ b + r)
    (e.1.trans t.1.symm) (e.2.trans t.2.symm) hm

private theorem sync16 : Sync 16 6 := by unfold Sync; decide +kernel
private theorem sync24 : Sync 24 7 := by unfold Sync; decide +kernel
private theorem sync36 : Sync 36 7 := by unfold Sync; decide +kernel
private theorem sync42 : Sync 42 10 := by unfold Sync; decide +kernel

/-- Arbitrary (even oversized) seeds are fine at all positive starts. -/
theorem positive_start (hf : Follows a f) (ha : 0 < a) (hm : a + 21 ≤ m) :
    f m = value m := by
  by_cases h16 : a ≤ 16
  · exact sync16.finish hf h16 (by omega)
  by_cases h24 : a ≤ 24
  · exact sync24.finish hf h24 (by omega)
  let k := (a - 25) / 18
  have hle : 25 + 18 * k ≤ a ∧ a ≤ 42 + 18 * k := by unfold k; omega
  by_cases h36 : a ≤ 36 + 18 * k
  · exact (sync36.repeat (by decide) k).finish hf h36 (by omega)
  · exact (sync42.repeat (by decide) k).finish hf hle.2 (by omega)

def Legal (a : Nat) (f : Nat → Nat) : Prop :=
  Follows a f ∧ f a ≤ (moves a).length ∧ f (a + 1) ≤ (moves (a + 1)).length

private theorem at_zero (hf : Legal 0 f) : f 13 = 0 ∧ f 14 = 1 := by
  have h0 : f 0 = 0 := Nat.eq_zero_of_le_zero (by simpa [moves] using hf.2.1)
  have h1 : f 1 ≤ 1 := by simpa [moves] using hf.2.2
  have test : ∀ x : Fin 2, run 0 (0, x.val) 13 = (0, 1) := by decide +kernel
  have hc : code (f 1) = f 1 := by unfold code; grind
  have hr := run_eq hf.1 (Nat.le_refl 0) 13
  rw [h0, hc, show code 0 = 0 by decide] at hr
  have he := test ⟨f 1, by omega⟩
  change run 0 (0, f 1) 13 = (0, 1) at he
  rw [hr] at he
  change (code (f 13), code (f 14)) = (0, 1) at he
  simp only [Prod.mk.injEq, code] at he
  grind

theorem bound (hf : Legal a f) (hm : a + 21 ≤ m) : f m = value m := by
  by_cases ha : a = 0
  · subst a
    have he := at_zero hf
    exact hf.1.tail (real_follows 0) (b := 13) (by decide)
      (he.1.trans (by decide +kernel)) (he.2.trans (by decide +kernel)) (by omega)
  exact positive_start hf.1 (by omega) hm

end IMark.Pair
