import IMark.Research.ScaledStars

/-!
# A finite separation test with the initial lower history fixed

For a nonunit scaling and one surviving divisor, the lower row starts
at heap 1. Its nonexistent earlier positions can be represented by zero
bits. Every certified pair of upper histories then remains distinct.
-/

namespace IMark.Long.Scaling.Machine

variable {u v k d i m x y r c : Nat} {U L z : Nat → Bool}

def push (u v : Nat) (b : Bool) (s : Nat) : Nat :=
  let flag := !(b || s.testBit (u-1) || s.testBit (v-1))
  ((s <<< 1) ||| flag.toNat) % 2^v

def run (u v : Nat) (B : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => push u v (B n) (run u v B s n)

def bits (u v : Nat) (B : Nat → Bool) (s m : Nat) := (run u v B s (m+1)).testBit 0

private theorem front (hv : 0 < v) (u s : Nat) (b : Bool) :
    (push u v b s).testBit 0 = !(b || s.testBit (u-1) || s.testBit (v-1)) := by
  simp only [push, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    hv, decide_true, Bool.true_and, show ¬ 0 ≥ 1 by decide, decide_false,
    Bool.false_and, Bool.false_or]
  generalize (!(b || s.testBit (u-1) || s.testBit (v-1))) = z
  cases z <;> decide

private theorem shift (hi : i+1 < v) (u s : Nat) (b : Bool) :
    (push u v b s).testBit (i+1) = s.testBit i := by
  have h (x : Bool) : x.toNat.testBit (i+1) = false := by
    rw [Nat.testBit_succ]
    cases x <;> simp
  simp [push, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, hi, h]

private theorem read (hi : i < v) (u s m : Nat) (B : Nat → Bool) :
    (run u v B s m).testBit i =
      if i < m then bits u v B s (m-1-i) else s.testBit (i-m) := by
  induction m generalizing i with
  | zero => simp [run]
  | succ m ih =>
    cases i with
    | zero => simp [bits]
    | succ i =>
      rw [run, shift hi, ih (by omega), show m+1-1-(i+1) = m-1-i by omega]
      simp

private theorem play (hu : 0 < u) (hv : u < v) (B : Nat → Bool) (s m : Nat) :
    bits u v B s m =
    !(B m || (if u ≤ m then bits u v B s (m-u) else s.testBit (u-1-m)) ||
      (if v ≤ m then bits u v B s (m-v) else s.testBit (v-1-m))) := by
  rw [bits, run, front (by omega), read (by omega : u-1 < v), read (by omega : v-1 < v)]
  simp only [show u-1 < m ↔ u ≤ m by omega, show v-1 < m ↔ v ≤ m by omega,
    show m-1-(u-1) = m-u by omega, show m-1-(v-1) = m-v by omega]

private theorem plays (hu : 0 < u) (hv : u < v) (B : Nat → Bool) (s : Nat) :
    Rank.Tracks u v 0 B (bits u v B s) := by
  intro n hn
  rw [play hu hv B s n, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem common (hu : 0 < u) (hv : u < v) (hs : Rank.Sync u v c U)
    (hm : c+v ≤ m) (x y : Nat) : run u v U x m = run u v U y m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < v
  · rw [read hi, read hi, ite_eq_left (by omega), ite_eq_left (by omega)]
    exact hs _ _ _ (plays hu hv _ _) (plays hu hv _ _) _ (by omega)
  cases m with
  | zero => omega
  | succ m => simp only [run, push, Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]

abbrev State := Nat × Nat × Nat × Nat

def many (u v d : Nat) (b : Bool) (s : Nat) : Nat :=
  let a := push u v false (push u v b s)
  if d = 2 then a else push u v false a

def next (u v d : Nat) (b : Bool) (s : State) : State :=
  let low := push u v b s.2.1
  ((s.1+1)%d, low, many u v d (low.testBit 0) s.2.2.1,
    many u v d (low.testBit 0) s.2.2.2)

/-- The block at the lower level may occur only at phase `r`. -/
def check (u v d r x y : Nat) (states : List State) : Bool :=
  states.contains (0,0,x,y) &&
  states.all fun s =>
    s.2.2.1 != s.2.2.2 && states.contains (next u v d false s) &&
      (s.1 != r || states.contains (next u v d true s))

theorem run_jump (hd : d = 2 ∨ d = 3)
    (hu : ∀ i, U (d*i) = z i) (hf : ∀ i, ¬ d ∣ i → U i = false)
    (u v x m : Nat) :
    run u v U x (d*(m+1)) = many u v d (z m) (run u v U x (d*m)) := by
  rcases hd with rfl | rfl
  · rw [Nat.mul_succ, run, run, hu, hf _ (by omega)]
    rfl
  · rw [Nat.mul_succ, run, run, run, hu, hf _ (by omega), hf _ (by omega)]
    rfl

theorem obstruct {states : List State} (hu : 0 < u) (hv : u < v)
    (hd : d = 2 ∨ d = 3) (hc : check u v d r x y states = true)
    (hl : ∀ i, L i = true → i%d = r)
    (hb : ∀ i, U (d*i) = bits u v L 0 i) (hf : ∀ i, ¬ d ∣ i → U i = false)
    (c : Nat) : ¬ Rank.Sync u v c U := by
  intro hs
  simp only [check, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    bne_iff_ne, Bool.or_eq_true_iff] at hc
  have h (m : Nat) :
      (m%d, run u v L 0 m, run u v U x (d*m), run u v U y (d*m)) ∈ states := by
    induction m with
    | zero => simpa [run] using hc.1
    | succ m ih =>
      obtain ⟨⟨_, he⟩, ht⟩ := hc.2 _ ih
      have hnext : next u v d (L m)
          (m%d, run u v L 0 m, run u v U x (d*m), run u v U y (d*m)) ∈ states := by
        cases hp : L m with
        | false => exact he
        | true => exact ht.resolve_left (fun hn => hn (hl _ hp))
      rw [run_jump hd hb hf, run_jump hd hb hf, run]
      simpa only [next, bits, run, Nat.mod_add_mod] using hnext
  have hne := (hc.2 _ (h (c+v))).1.1
  exact hne (common hu hv hs (by rcases hd with rfl | rfl <;> omega) x y)

theorem from_row (hu : 0 < u) (hv : u < v) (hk : r < k) (m : Nat) :
    bits u v (fun i => Rank.block (k*u) (k*v) 0 (r+k*i)) 0 m =
      decide (value (k*u) (k*v) (r+k*m) = 0) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hpos : 0 < k := by omega
    have legal (s : Nat) : k*s ≤ r+k*m ↔ s ≤ m := by
      constructor
      · intro hh
        by_cases hl : s ≤ m
        · exact hl
        have := Nat.mul_le_mul_left k (show m+1 ≤ s by omega)
        rw [Nat.mul_succ] at this
        omega
      intro hh
      have := Nat.mul_le_mul_left k hh
      omega
    have sub (s : Nat) (h : s ≤ m) : r+k*m-k*s = r+k*(m-s) := by
      rw [Nat.add_sub_assoc (Nat.mul_le_mul_left k h), Nat.mul_sub_left_distrib]
    rw [play hu hv]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, value_eq, mex_eq_zero_iff]
    by_cases h : u ≤ m
    · rw [ite_eq_left h, ih (m-u) (by omega)]
      by_cases h' : v ≤ m
      · rw [ite_eq_left h', ih (m-v) (by omega)]
        simp [moves, IMark.moves, Nat.mul_pos_iff_of_pos_left hpos, hu, legal, h, h',
          show 0 < v by omega, sub u h, sub v h', Rank.block, divValues]
        grind
      simp [moves, IMark.moves, Nat.mul_pos_iff_of_pos_left hpos, hu, legal, h, h',
        sub u h, Rank.block, divValues]
      grind
    have h' : ¬ v ≤ m := by omega
    simp [moves, IMark.moves, legal, h, h', Rank.block, divValues]

/-- Check a separation certificate for a scaled game in which a single
divisor survives on the chosen rows. -/
theorem no_bound {states : List State} (hu : 0 < u) (hv : u < v)
    (hk : 1 < k) (h : Solo k d) (hr : ∀ i, (i+k)%d = 0 → i%d = r)
    (hcert : check u v d r x y states = true) (c : Nat) : ¬ PaperBound (k*u) (k*v) c := by
  intro hc
  have hk' : 0 < k := by omega
  have ht := Rank.to_layer (Nat.mul_pos hk' hu) (Nat.mul_lt_mul_of_pos_left hv hk') hc 0
  have hs := sync_stride hu hv hk' d ht
  apply obstruct (L := fun i => Rank.block (k*u) (k*v) 0 (1+k*i))
    hu hv (h.imp And.left And.left) hcert _ _ _ _ hs
  · intro i hi
    simp [Rank.block] at hi
    exact hr i ((solo_arithmetic h i).1 (Tracks.gate_dvd hi))
  · intro i
    rw [from_row hu hv hk]
    exact solo_letter h u v i
  intro i hi
  simp [Rank.block]
  exact fun hg => hi ((solo_arithmetic h i).2 (Tracks.gate_dvd hg))

end IMark.Long.Scaling.Machine
