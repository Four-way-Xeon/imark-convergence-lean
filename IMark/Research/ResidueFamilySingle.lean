import IMark.Research.ResidueFamily

/-!
# A single exact divisor for the two subtraction pairs of sum five

For any `d > 1` each game with `D = [d]` fails to synchronize uniformly.
The residue classes 0, 2, 3 and 4 are treated in `ResidueFamily`. The new
case is `d ≡ 1 (mod 5)`, where real five-periodic intervals reproduce at
a larger scale. The finite calculations below concern the four-bit
subtraction memory only. The iteration to arbitrary length is inductive.
-/

namespace IMark.Residue

namespace Single

variable {u v d a m n j L : Nat}

abbrev State := Bool × Bool × Bool × Bool

local instance (P : State → Prop) [∀ s, Decidable (P s)] :
    Decidable (∀ s, P s) :=
  decidable_of_iff (∀ a b c d : Bool, P (a,b,c,d))
    ⟨fun h s => h s.1 s.2.1 s.2.2.1 s.2.2.2, fun h a b c d => h (a,b,c,d)⟩

/-- Would the next position be zero in the absence of a division block?
The oldest bit is first. Only the pairs with sum five are used. -/
def hit (u : Nat) (s : State) : Bool :=
  if u = 1 then !(s.1 || s.2.2.2) else !(s.2.1 || s.2.2.1)

def push (u : Nat) (s : State) (block : Bool) : State :=
  (s.2.1, s.2.2.1, s.2.2.2, hit u s && !block)

def free (u : Nat) (s : State) := push u s false

def run (u : Nat) (s : State) : Nat → State
  | 0 => s
  | n+1 => free u (run u s n)

def cycle (u : Nat) (s : State) : Prop := run u s 5 = s

instance (u : Nat) (s : State) : Decidable (cycle u s) := inferInstanceAs (Decidable (_ = s))

/-- One possible block followed by five free steps. -/
def frame (u : Nat) (s : State) (b : Bool) := run u (push u s b) 5

/-- Disjoint cyclic outputs at the smaller and larger scales. -/
def apart (u : Nat) (s t : State) : Prop :=
  cycle u s ∧ cycle u t ∧
    ∀ i : Fin 5, hit u (run u s i.val) = true → hit u (run u t i.val) = false

instance (u : Nat) (s t : State) : Decidable (apart u s t) := by
  unfold apart
  infer_instance

/-- Process successive inputs from a free smaller-scale state. -/
def feed (u : Nat) (s t : State) : Nat → State
  | 0 => t
  | n+1 => frame u (feed u s t n) (hit u (run u s n))

private theorem frame_cycle (h : Five u v) :
    ∀ (s : State) (b : Bool), cycle u (frame u s b) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem settle (h : Five u v) :
    ∀ s t : State, cycle u s → apart u (run u s 6) (feed u s t 6) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem gap (h : Five u v) :
    ∀ s : State, cycle u s → ∃ i : Fin 5,
      hit u (run u s i.val) = false ∧ hit u (run u s (i.val+u)) = false := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem apart_step (h : Five u v) :
    ∀ s t : State, apart u s t →
      push u t (hit u s) = free u t ∧ apart u (free u s) (free u t) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem run_add (u : Nat) (s : State) (i j : Nat) :
    run u s (i+j) = run u (run u s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (free u) ih

private theorem cycle_run {s : State} (h : cycle u s) (j : Nat) :
    cycle u (run u s j) := by
  unfold cycle at *
  rw [← run_add, Nat.add_comm j 5, run_add, h]

private theorem run_mod {s : State} (h : cycle u s) (n : Nat) :
    run u s n = run u s (n % 5) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 5
    · rw [Nat.mod_eq_of_lt hn]
    unfold cycle at h
    calc
      _ = run u s (5 + (n-5)) := by rw [show 5 + (n-5) = n by omega]
      _ = run u s (n-5) := by rw [run_add, h]
      _ = _ := by rw [ih (n-5) (by omega), Nat.mod_eq_sub_mod (by omega : n ≥ 5)]

/-! ## Connecting the state machine to the actual game -/

def zeroAt (u v d m : Nat) : Bool := decide (value u v [d] m = 0)

def before (u v d m k : Nat) : Bool :=
  if k ≤ m then zeroAt u v d (m-k) else false

def memory (u v d m : Nat) : State :=
  (before u v d m 4, before u v d m 3, before u v d m 2, before u v d m 1)

def gate (u v d m : Nat) : Bool :=
  if 0 < m ∧ d ∣ m then zeroAt u v d (m/d) else false

private theorem bit_eq (h : Five u v) (hd : 1 < d) (m : Nat) :
    zeroAt u v d m = (hit u (memory u v d m) && !gate u v d m) := by
  apply Bool.eq_iff_iff.mpr
  unfold zeroAt
  rw [decide_eq_true_iff, value_eq, mex_eq_zero_iff]
  have hu : 0 < u := by unfold Five at h; omega
  have hv : 0 < v := by unfold Five at h; omega
  simp only [moves, IMark.moves, hu, hv, true_and, divisions]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [hit, memory, before, gate] <;>
    split <;> split <;> split <;> simp_all [zeroAt] <;> grind

private theorem memory_step (h : Five u v) (hd : 1 < d) (m : Nat) :
    memory u v d (m+1) = push u (memory u v d m) (gate u v d m) := by
  rw [show push u (memory u v d m) (gate u v d m) =
    ((memory u v d m).2.1, (memory u v d m).2.2.1,
      (memory u v d m).2.2.2, zeroAt u v d m) by rw [push, bit_eq h hd]]
  simp [memory, before]

private theorem zero_last (u v d m : Nat) :
    zeroAt u v d m = (memory u v d (m+1)).2.2.2 := by
  simp [memory, before]

private theorem gate_at (hd : 1 < d) (ha : 0 < a) :
    gate u v d (d*a) = zeroAt u v d a := by
  have hp : 0 < d := by omega
  rw [gate, ite_eq_left ⟨Nat.mul_pos hp ha, Nat.dvd_mul_right _ _⟩,
    Nat.mul_div_cancel_left _ hp]

private theorem gate_between (a : Nat) (hj : 0 < j) (hj' : j < d) :
    gate u v d (d*a+j) = false := by
  rw [gate, ite_eq_right]
  intro h
  have hdj : d ∣ j := (Nat.dvd_add_right (Nat.dvd_mul_right d a)).mp h.2
  have := Nat.le_of_dvd hj hdj
  omega

/-- A contiguous interval where all real transitions equal the free
ones. A division option may be zero at a position that was already
blocked by subtraction. -/
def Quiet (u v d a L : Nat) : Prop :=
  ∀ i, i < L → memory u v d (a+i+1) = free u (memory u v d (a+i))

def Clean (u v d a L : Nat) : Prop :=
  cycle u (memory u v d a) ∧ Quiet u v d a L

private theorem Quiet.memory_eq (h : Quiet u v d a L) (hn : n ≤ L) :
    memory u v d (a+n) = run u (memory u v d a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, h n (by omega), ih (by omega), run]

private theorem Quiet.bit (h : Quiet u v d a L) (hn : n < L) :
    zeroAt u v d (a+n) = hit u (run u (memory u v d a) n) := by
  rw [zero_last, h n hn, h.memory_eq (by omega : n ≤ L)]
  simp [free, push]

private theorem Clean.drop (h : Clean u v d a L) (hn : n ≤ L) :
    Clean u v d (a+n) (L-n) := by
  refine ⟨?_, ?_⟩
  · rw [h.2.memory_eq hn]
    exact cycle_run h.1 n
  · intro i hi
    rw [Nat.add_assoc a n i]
    exact h.2 _ (by omega)

/-! ## Passing from a smaller position to the block it controls -/

private theorem quiet_between (h : Five u v) (hd : 1 < d) (a : Nat) :
    Quiet u v d (d*a+1) (d-1) := by
  intro i hi
  rw [memory_step h hd, Nat.add_assoc (d*a) 1 i,
    gate_between a (by omega : 0 < 1+i) (by omega)]
  rfl

private theorem frame_eq (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1)
    (ha : 0 < a) :
    memory u v d (d*(a+1)) = frame u (memory u v d (d*a)) (zeroAt u v d a) := by
  have hq := (quiet_between h hd a).memory_eq (Nat.le_refl (d-1))
  rw [Nat.mul_succ, show d*a+d = d*a+1+(d-1) by omega, hq, memory_step h hd,
    gate_at hd ha]
  rw [show d-1 = 5+(d-6) by omega, run_add]
  change run u (frame u _ _) (d-6) = _
  rw [run_mod (frame_cycle h _ _), show (d-6) % 5 = 0 by omega]
  rfl

private theorem feed_eq (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1)
    (ha : 0 < a) (hq : Quiet u v d a L) (hn : n ≤ L) :
    memory u v d (d*(a+n)) =
      feed u (memory u v d a) (memory u v d (d*a)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, frame_eq h hd hr (by omega), hq.bit (by omega : n < L),
      ih (by omega), feed]

private theorem quiet_block (h : Five u v) (hd : 1 < d) (ha : 0 < a)
    (he : push u (memory u v d (d*a)) (zeroAt u v d a) = free u (memory u v d (d*a))) :
    Quiet u v d (d*a) d := by
  intro i hi
  cases i with
  | zero =>
    change memory u v d (d*a+1) = free u (memory u v d (d*a))
    rw [memory_step h hd, gate_at hd ha, he]
  | succ i =>
    rw [memory_step h hd, gate_between a (by omega : 0 < i+1) hi]
    rfl

private theorem apart_clean (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1)
    (ha : 0 < a) (hq : Quiet u v d a L)
    (ht : apart u (memory u v d a) (memory u v d (d*a))) :
    Clean u v d (d*a) (d*L) := by
  induction L generalizing a with
  | zero => exact ⟨ht.2.1, by intro i hi; omega⟩
  | succ L ih =>
    have hz := hq.bit (show 0 < L+1 by omega)
    rw [Nat.add_zero, run] at hz
    obtain ⟨he, hn⟩ := apart_step h _ _ ht
    rw [← hz] at he
    have hblock := quiet_block h hd ha he
    have hstep : memory u v d (d*(a+1)) = free u (memory u v d (d*a)) := by
      rw [Nat.mul_succ, hblock.memory_eq (Nat.le_refl d), run_mod ht.2.1, hr]
      rfl
    have hq' := (Clean.drop (u := u) (v := v) (d := d) (a := a) (L := L+1)
      ⟨ht.1, hq⟩ (by omega : 1 ≤ L+1)).2
    rw [Nat.add_sub_cancel] at hq'
    have hp : memory u v d (a+1) = free u (memory u v d a) := hq 0 (by omega)
    rw [← hp, ← hstep] at hn
    have hrest := ih (by omega : 0 < a+1) hq' hn
    refine ⟨ht.2.1, ?_⟩
    intro i hi
    by_cases hsmall : i < d
    · exact hblock i hsmall
    · rw [Nat.mul_succ] at hi
      rw [show d*a+i = d*(a+1)+(i-d) by rw [Nat.mul_succ]; omega]
      exact hrest.2 _ (by omega)

/-- Six smaller-scale inputs put the two states into disjoint cycles.
The rest of the interval then expands by the factor `d`. -/
theorem expand (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1)
    (ha : 0 < a) (hc : Clean u v d a L) (hl : 6 ≤ L) :
    Clean u v d (d*(a+6)) (d*(L-6)) := by
  have hs := settle h (memory u v d a) (memory u v d (d*a)) hc.1
  rw [← hc.2.memory_eq hl, ← feed_eq h hd hr ha hc.2 hl] at hs
  exact apart_clean h hd hr (by omega) (hc.drop hl).2 hs

/-! ## An initial interval and unbounded growth -/

private theorem early (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1) :
    zeroAt u v d 3 = false ∧ zeroAt u v d 4 = false := by
  have hq : Quiet u v d 0 d := by
    intro i hi
    have he : gate u v d (0+i) = false := by
      rw [gate, ite_eq_right]
      intro hx
      have := Nat.le_of_dvd hx.1 hx.2
      omega
    rw [memory_step h hd, he]
    rfl
  have h3 := hq.bit (by omega : 3 < d)
  have h4 := hq.bit (by omega : 4 < d)
  rw [Nat.zero_add] at h3 h4
  rw [h3, h4]
  have h0 : memory u v d 0 = (false,false,false,false) := by simp [memory, before]
  rw [h0]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

/-- The blocks controlled by heaps 3 and 4 are free. The preceding
block has already placed the memory on a cycle. -/
theorem initial (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1) :
    Clean u v d (d*3) (d*2) := by
  have he := early h hd hr
  constructor
  · rw [frame_eq h hd hr (by decide : 0 < 2)]
    exact frame_cycle h _ _
  · intro i hi
    have hgate : gate u v d (d*3+i) = false := by
      rw [gate]
      split
      · have hlo : 3 ≤ (d*3+i) / d := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
          omega
        have hhi : (d*3+i) / d < 5 := by
          apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
          omega
        have : (d*3+i)/d = 3 ∨ (d*3+i)/d = 4 := by omega
        rcases this with hh | hh
        · rw [hh, he.1]
        · rw [hh, he.2]
      · rfl
    rw [memory_step h hd, hgate]
    rfl

theorem long_clean (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1) (n : Nat) :
    ∃ a L, 0 < a ∧ 8+n ≤ L ∧ Clean u v d a L := by
  induction n with
  | zero => exact ⟨_, _, by omega, by omega, initial h hd hr⟩
  | succ n ih =>
    obtain ⟨b, K, hb, hK, hc⟩ := ih
    have hg := Nat.mul_le_mul_right (K-6) (by omega : 6 ≤ d)
    exact ⟨_, _, Nat.mul_pos (by omega) (by omega), by omega, expand h hd hr hb hc (by omega)⟩

/-- A nonzero phase of a clean interval gives a progression of free
division inputs at the larger scale, since multiplication by `d`
preserves the phase modulo five. -/
private theorem off {b c : Nat} (hd : 1 < d) (hr : d % 5 = 1)
    (hc : Clean u v d a L) (hl : 8+c ≤ L) (hb : b ≤ 6)
    (hz : hit u (run u (memory u v d a) b) = false) (hj : j ≤ c) :
    0 ∉ divValues u v [d] (d*a+b+j*5) := by
  intro h
  obtain ⟨y, hy, he⟩ := List.mem_map.mp h
  obtain ⟨e, he', _, _, hdiv, rfl⟩ := mem_divisions.mp hy
  have heq : e = d := List.mem_singleton.mp he'
  subst e
  let q := (d*a+b+j*5)/d
  have hm : d*q = d*a+b+j*5 := Nat.mul_div_cancel' hdiv
  have hqa : a ≤ q := Nat.le_of_mul_le_mul_left (by omega : d*a ≤ d*q) (by omega)
  have ht : d*(q-a) = b+j*5 := by rw [Nat.mul_sub, hm]; omega
  have hk : q-a < L := by
    have := Nat.mul_le_mul_right L (show 6 ≤ d by omega)
    exact Nat.lt_of_mul_lt_mul_left (by omega : d*(q-a) < d*L)
  have hr' : (q-a) % 5 = b % 5 := by
    have hm' := congrArg (fun x => x % 5) ht
    change d*(q-a) % 5 = (b+j*5) % 5 at hm'
    rwa [← Nat.mod_mul_mod d (q-a) 5, hr, Nat.one_mul, Nat.add_mul_mod_self_right] at hm'
  have hn : zeroAt u v d q = false := by
    have hbit := hc.2.bit hk
    rw [Nat.add_sub_of_le hqa, run_mod hc.1, hr', ← run_mod hc.1] at hbit
    exact hbit.trans hz
  have hs : zeroAt u v d q = true := decide_eq_true he
  exact Bool.false_ne_true (hn.symm.trans hs)

theorem no_bound (h : Five u v) (hd : 1 < d) (hr : d % 5 = 1) (c : Nat) :
    ¬ PaperBound u v [d] c := by
  obtain ⟨a, L, ha, hl, hc⟩ := long_clean h hd hr c
  obtain ⟨b, hb, hb'⟩ := gap h _ hc.1
  have hu : 0 < u := by unfold Five at h; omega
  have hv : u < v := by unfold Five at h; omega
  have hp : u+v = 5 := by unfold Five at h; omega
  have hd' : d ≤ d*a := by simpa using Nat.mul_le_mul_left d ha
  apply no_bound_of_two_gaps hu hv (show v ≤ d*a+b.val by omega)
  · intro j _ hj
    rw [hp]
    exact off hd hr hc hl (by omega) hb hj
  · intro j _ hj
    rw [hp, Nat.add_assoc (d*a) b.val u]
    exact off hd hr hc hl (by omega) hb' hj

end Single

/-- For both subtraction pairs `{1,4}` and `{2,3}`, every single
divisor greater than one gives a game without a uniform convergence
bound. The argument for residue one uses arbitrarily long genuine
intervals, and does not require one fixed start to fail forever. -/
theorem no_bound_five_single {u v d : Nat} (h : Five u v) (hd : 1 < d) (c : Nat) :
    ¬ PaperBound u v [d] c := by
  have cases : (d % 5 = 0 ∨ d % 5 = 2) ∨ d % 5 = 1 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases cases with h02 | h1 | h3 | h4
  · exact no_bound_five_02 h (by simp) (by simpa using And.intro hd h02) c
  · exact Single.no_bound h hd h1 c
  · exact no_bound_five_3 h (by simp) (by simpa using h3) c
  · have hd' : ∀ e ∈ [d], 1 < e ∧ 5 ∣ e+1 := by
      intro e he
      have : e = d := List.mem_singleton.mp he
      omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (reflected_evens (v := 4) (by decide) (by decide) (by simp) hd').2 c
    · exact (reflected_band (u := 2) (v := 3) (by decide) (by decide) (by decide)
        (by simp) hd').2 c

end IMark.Residue
