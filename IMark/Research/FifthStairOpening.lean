import IMark.Research.FifthStairEnds
import IMark.Research.FifthStairBridge

/-!
# The first lower bound from the actual opening

The two seeds at heap zero are 0000 and 0011 for (1,4), or 000 and
001 for (2,3). The first complete block starts at d. Before it we use
only subtraction updates. We then scan the suffix of row zero, u full
rows and the first 2u-1 children of row u+1. This reaches the desired
marker directly, including the (2,3) marker with leading digit three.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k i : Nat} {F : Nat → Nat}

private def openingWord (t : Kind) (b : Bool) : Raw t :=
  ⟨if b then (if u t = 1 then 5 else 1) else 0,
    (by decide +kernel : ∀ s : Kind, ∀ bit : Bool,
      (if bit then (if u s = 1 then 5 else 1) else 0) < count s) t b⟩

private theorem opening_legal : ∀ t : Kind, ∀ b : Bool, OpeningSeed t (openingWord t b) :=
  by decide +kernel

private theorem plain_before (x : Raw t) (hi : v t+i ≤ d t k) :
    steps (stream t k) (v t) i x = Nat.repeat (plain t) i x := by
  have bd := bounds t
  induction i with
  | zero => rfl
  | succ i ih =>
    have free := free_step (t := t) (k := k) (i := v t+i) 0 (by omega) (by omega)
    rw [Nat.mul_zero, Nat.zero_add] at free
    rw [steps, Function.comp_apply, free, ih (by omega)]
    rfl

private def incoming (t : Kind) (k : Nat) (b : Bool) :=
  Nat.repeat (plain t) (d t k-v t) (openingWord t b)

/-- For the seed 0011 at divisors 11 and 16 the actual memories differ,
but their codes agree. The raw memory itself stabilizes from 16 on. -/
private theorem fixed_start : ∀ t : Kind, ∀ b : Bool, small t = false →
    encode t (incoming t 1 b) = encode t (incoming t 0 b) ∧
    Nat.repeat (plain t) 5 (incoming t 1 b) = incoming t 1 b := by decide +kernel

private theorem incoming_code (t : Kind) (k : Nat) (b : Bool) :
    encode t (incoming t k b) = encode t (incoming t 0 b) := by
  cases e : small t with
  | true => simp only [incoming, d, e, ↓reduceIte]
  | false =>
    cases k with
    | zero => rfl
    | succ k =>
      have fixed := fixed_start t b e
      have same : incoming t (k+1) b = incoming t 1 b := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have step : incoming t (k+1+1) b = Nat.repeat (plain t) 5 (incoming t (k+1) b) := by
            have bd := bounds t
            unfold incoming
            rw [show d t (k+1+1)-v t = d t (k+1)-v t+5 by simp [d,e]; omega]
            rfl
          rw [step, ih]
          exact fixed.2
      rw [same, fixed.1]

private def approach (t : Kind) (x : Code) :=
  let z := suffixRow t 0 0 0 1 x
  let r := cut t (up 0) 0 1 z (u t)
  compose t 0 (child t 0 (u t+1)) r (jump t)

private theorem scan_opening (t : Kind) (k : Nat) (x : Code) :
    scan t k 0 1 x (d t k*(u t+1)+jump t-1) = approach t x := by
  have hd := large t k
  have bd := bounds t
  have hj := digits t
  have first : 1+(d t k-1) = d t k*1 := by omega
  have whole : 1+(d t k-1+d t k*u t) = d t k*(u t+1) := by rw [Nat.mul_succ]; omega
  have len : d t k*(u t+1)+jump t-1 = d t k-1+d t k*u t+jump t := by
    rw [Nat.mul_succ]
    omega
  rw [len, scan_add, whole, rowPrefix _ _ _ (by omega), at_small _ _ (by omega),
    scan_add, first, rows, in_zero 0 x (by omega), in_zero (up 0) _ (by omega)]
  unfold approach
  rw [← suffix_ok k (by decide) (start_stable t x)]
  rfl

private def closeOpening (t : Kind) (b : Bool) : Raw t :=
  let a := child t (child t 0 (u t+1)) (jump t)
  let x := decode t (approach t (encode t (incoming t 0 b)))
  Nat.repeat (plain t) (v t-1) (gate t (out t a) x)

private theorem close_digit : ∀ t : Kind, ∀ b : Bool,
    (game t 0).atDigit (closeOpening t b) 0 = (if b then 3 else 2) := by decide +kernel

private theorem opening_result (t : Kind) (k : Nat) (b : Bool) :
    Until t k (v t) (stone (d t k) (jump t) (u t+1) 0) (openingWord t b) =
      closeOpening t b := by
  have hd := large t k
  have bd := bounds t
  have hj := digits t
  let q := d t k*(u t+1)+jump t
  have hq : 1 < q := by unfold q; rw [Nat.mul_succ]; omega
  have span : d t k*q = d t k + d t k*(q-1) := by
    rw [Nat.add_comm (d t k), ← Nat.mul_succ, show (q-1).succ=q by omega]
  have total : d t k*q = d t k-v t+d t k*(q-1)+v t := by omega
  have middle : v t+(d t k-v t+d t k*(q-1)) = d t k*q := by omega
  have start : steps (stream t k) (v t) (d t k-v t) (openingWord t b) = incoming t k b :=
    plain_before _ (by omega)
  have blocks := scan_blocks (t := t) (k := k) (n := 1) (m := q-1) (by decide)
    (by omega) (incoming t k b)
  rw [Nat.mul_one, incoming_code, show q = d t k*(u t+1)+jump t from rfl,
    scan_opening] at blocks
  have last (x : Raw t) : steps (stream t k) (d t k*q) (v t) x =
      Nat.repeat (plain t) (v t-1) (gate t (out t (child t (child t 0 (u t+1)) (jump t))) x) := by
    have a := initial (k := k) (n := q) (i := v t-1) (by omega) x (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v t)] at a
    have digit : letter t k q = child t (child t 0 (u t+1)) (jump t) := by
      unfold q
      rw [at_digit _ (by omega), at_small _ _ (by omega)]
    rwa [digit] at a
  rw [Until, stone_zero, Nat.add_sub_cancel]
  change steps (stream t k) (v t) (d t k*q) (openingWord t b) = closeOpening t b
  rw [total, steps_add, middle, steps_add, start, Nat.add_sub_of_le (by omega : v t ≤ d t k),
    blocks, last]
  rfl

private theorem opening_lower (ex : (game t k).ExactWait F) :
    stone (d t k) (jump t) (u t+1) 0+1 ≤ F 0 := by
  have hd := large t k
  have bd := bounds t
  have hj := digits t
  have pos : 0 < d t k*(u t+1)+jump t := by omega
  have big := Nat.le_mul_of_pos_right (d t k) pos
  refine opening_ge ex (by rw [stone_zero]; omega)
    (opening_legal t false) (opening_legal t true) ?_
  rw [Nat.add_sub_cancel, opening_result, opening_result]
  intro same
  have eq := congrArg (fun x => (game t 0).atDigit x 0) same
  change (game t 0).atDigit (closeOpening t false) 0 =
    (game t 0).atDigit (closeOpening t true) 0 at eq
  rw [close_digit, close_digit] at eq
  contradiction

theorem opening14 (ht : u t = 1) (ex : (game t k).ExactWait F) :
    stone (d t k) 1 2 0+1 ≤ F 0 := by
  simpa only [jump, ht] using opening_lower ex

theorem opening23 (ht : u t = 2) (ex : (game t k).ExactWait F) :
    stone (d t k) 3 3 0+1 ≤ F 0 := by
  simpa only [jump, ht] using opening_lower ex

end IMark.Driven.Fifth.Stair
