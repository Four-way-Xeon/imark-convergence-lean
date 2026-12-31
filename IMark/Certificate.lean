import IMark.Bits
import IMark.Classification

/-!
# Soundness of a two-bit-plane certificate

The two planes record the predicates G(i) = 0 and G(i) = 1. Both
predicates are closed under the mex recurrence. No higher values need
to be distinguished for the witnesses used here.
-/

namespace IMark.Bits

variable {s i m n k z o t b : Nat} {D : List Nat} {f : Nat → Nat}

theorem mex_eq_one_iff (xs : List Nat) :
    mex xs = 1 ↔ 0 ∈ xs ∧ 1 ∉ xs := by
  constructor
  · intro h
    exact ⟨mem_of_lt_mex (by omega), by simpa [h] using mex_not_mem xs⟩
  · rintro ⟨h0, h1⟩
    have hne : mex xs ≠ 0 := fun he => (mex_eq_zero_iff xs).mp he h0
    have hle : ¬ 1 < mex xs := fun ht => h1 (mem_of_lt_mex ht)
    omega

/-- Complement on precisely the low n bits. -/
def flipLow (n x : Nat) : Nat :=
  let low := (1 <<< n) - 1
  (x &&& low) ^^^ low

theorem flipLow_spec {x : Nat} (hi : i < n) :
    (flipLow n x).testBit i = true ↔ ¬ x.testBit i = true := by
  simp [flipLow, hi, Nat.shiftLeft_eq]

/-- Two finite equations, checked by kernel reduction. -/
def valid (s : Nat) (D : List Nat) (n k z o : Nat) : Bool :=
  decide (n ≤ 2 ^ k) &&
  (flipLow n (signals s D k z) == z) &&
  ((signals s D k z &&& flipLow n (signals s D k o)) == o)

def Accurate (s : Nat) (D : List Nat) (n z o : Nat) : Prop :=
  ∀ i, i < n → (z.testBit i = true ↔ grundy s D i = 0) ∧
    (o.testBit i = true ↔ grundy s D i = 1)

private theorem read_moves {x v : Nat} (hs : 0 < s) (hi : i < 2 ^ k)
    (ih : ∀ j, j < i → (Nat.testBit x j = true ↔ grundy s D j = v)) :
    (signals s D k x).testBit i = true ↔ v ∈ (moves s D i).map (grundy s D) := by
  rw [signals_spec hs hi, List.mem_map]
  exact exists_congr (fun _ => and_congr_right (fun h => ih _ (move_lt h)))

/-- Well-foundedness of the game turns prefix equations into true labels. -/
theorem sound (hs : 0 < s) (h : valid s D n k z o = true) : Accurate s D n z o := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hn, hz⟩, ho⟩ := h
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hi' := Nat.lt_of_lt_of_le hi hn
    have h0 := read_moves (x := z) (D := D) (v := 0) hs hi'
      (fun j hj => (ih j hj (by omega)).1)
    have h1 := read_moves (x := o) (D := D) (v := 1) hs hi'
      (fun j hj => (ih j hj (by omega)).2)
    rw [grundy_eq s D i, mex_eq_zero_iff, mex_eq_one_iff]
    constructor
    · rw [← hz, flipLow_spec hi, h0]
    · rw [← ho, Nat.testBit_and, Bool.and_eq_true, flipLow_spec hi, h0, h1]

/-- Code 2 groups every value greater than or equal to two. -/
def code (v : Nat) : Nat := if v = 0 then 0 else if v = 1 then 1 else 2

theorem code_mex (xs : List Nat) :
    code (mex xs) = if 0 ∈ xs then (if 1 ∈ xs then 2 else 1) else 0 := by
  unfold code
  split <;> split <;> simp_all [mex_eq_zero_iff, mex_eq_one_iff] <;> grind

/-- Propagate a coded guess using just the two certified planes. -/
def update (D : List Nat) (z o m p : Nat) : Nat :=
  let qs := divisions D m
  if p == 0 || qs.any (Nat.testBit z) then
    if p == 1 || qs.any (Nat.testBit o) then 2 else 1
  else 0

theorem Accurate.update_eq (h : Accurate s D n z o)
    (hsmall : ∀ q ∈ divisions D m, q < n) (v : Nat) :
    update D z o m (code v) = code (mex (v :: divValues s D m)) := by
  have plane (x b : Nat) (hc : ∀ q, q < n → (Nat.testBit x q = true ↔ grundy s D q = b)) :
      (divisions D m).any (Nat.testBit x) = true ↔ b ∈ divValues s D m := by
    rw [List.any_eq_true, divValues, List.mem_map]
    exact exists_congr (fun q => and_congr_right fun hq => hc q (hsmall q hq))
  have h0 := plane z 0 (fun q hq => (h q hq).1)
  have h1 := plane o 1 (fun q hq => (h q hq).2)
  have c0 : code v = 0 ↔ 0 = v := by unfold code; grind
  have c1 : code v = 1 ↔ 1 = v := by unfold code; grind
  rw [code_mex]
  simp only [update, Bool.or_eq_true, beq_iff_eq, h0, h1, c0, c1, List.mem_cons]

/-- Evaluate the guess at one requested heap, looking back through at
most `fuel` subtractions to reach a constant seed. -/
def replay (s : Nat) (D : List Nat) (z o a b : Nat) : Nat → Nat → Nat
  | 0, _ => code b
  | fuel + 1, m =>
    if a + s ≤ m then update D z o m (replay s D z o a b fuel (m - s))
    else code b

theorem Accurate.replay_eq {a fuel : Nat} (h : Accurate s D n z o)
    (hs : 0 < s) (hm : m < 2 * n) (hroom : m < a + s + fuel) :
    replay s D z o a b fuel m = code (guess s D a (fun _ => b) m) := by
  induction fuel generalizing m with
  | zero =>
    rw [replay, guess_seed _ _ (by omega)]
  | succ fuel ih =>
    rw [replay]
    split
    · rename_i hstep
      rw [guess_follows hs D a (fun _ => b) m hstep, ih (by omega) (by omega)]
      apply h.update_eq
      intro q hq
      obtain ⟨d, _, hd, _, hdv, rfl⟩ := mem_divisions.mp hq
      have he := Nat.mul_div_cancel' hdv
      have := Nat.mul_le_mul_right (m / d) (show 2 ≤ d by omega)
      omega
    · rw [guess_seed _ _ (by omega)]

/-- Verify the prefix and compare the two traces at offset c-1.
The certificate only needs to cover possible division followers. -/
def check (s : Nat) (D : List Nat) (c a k : Nat) (planes : Nat × Nat) : Bool :=
  let n := (a + (c - 1)) / 2 + 1
  let (z, o) := planes
  valid s D n k z o &&
    (replay s D z o a 0 c (a + (c - 1)) != replay s D z o a 1 c (a + (c - 1)))

theorem sharp_checked {a c : Nat} {planes : Nat × Nat} (hs : 0 < s)
    (hu : ConvergesIn s D c) (ha : s ≤ a) (hc : check s D c a k planes = true) :
    Sharp s D c := by
  obtain ⟨z, o⟩ := planes
  simp only [check, Bool.and_eq_true, bne_iff_ne] at hc
  obtain ⟨hvalid, hne⟩ := hc
  have h := sound hs hvalid
  have hz := legal_const (D := D) hs ha (by decide : 0 ≤ 1)
  have ho := legal_const (D := D) hs ha (by decide : 1 ≤ 1)
  apply sharp_of_witness hs hu hz ho
  rw [h.replay_eq hs (by omega) (by omega), h.replay_eq hs (by omega) (by omega)] at hne
  exact fun he => hne (congrArg code he)

end IMark.Bits
