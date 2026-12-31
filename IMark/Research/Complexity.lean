import IMark.LongGame

/-!
# A factor-complexity obstruction to convergence

Consider two subtractions `u < v` and divisions by 2 and 3. If a uniform
convergence bound `c` exists, then the number of different length-`L`
blocks in the true Grundy sequence is bounded by a polynomial in `L`.

We work backwards from a right endpoint `x`. At division depth `k` there
are at most `k+1` distinct endpoints `x / (2^i * 3^(k-i))`. We show that
short blocks there, together with the residue of `x` modulo `6^k`,
determine the entire block of length `2^k` ending at `x`. Small endpoints
are recorded directly. All divisions in the argument are exact game
moves whenever used by the recurrence.
-/

namespace IMark.Long.Complexity

variable {u v a b c i j k r t x y w : Nat}

/-- Equality of two blocks, reading from right to left. -/
def Agree (u v x y w : Nat) : Prop :=
  ∀ r < w, value u v (x - r) = value u v (y - r)

private theorem within_moves (u v m : Nat) : value u v m ≤ (moves u v m).length := by
  have h : List.range (value u v m) ⊆ (moves u v m).map (value u v) := by
    intro i hi
    apply mem_of_lt_mex
    have e := List.mem_range.mp hi
    rwa [value_eq u v m] at e
  simpa using List.nodup_range.length_le_of_subset h

theorem digit_lt (u v m : Nat) : value u v m < 5 := by
  have hd : (divisions [2,3] m).length ≤ 2 := List.length_filterMap_le _ _
  have h := within_moves u v m
  unfold moves IMark.moves at h
  split at h <;> split at h <;> simp only [List.length_cons] at h <;> omega

/-- All-zero seeds are legal even at the beginning of the game. -/
private theorem reset (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (a : Nat) : guess u v a 0 (a+c) = value u v (a+c) := by
  have hg : Legal u v a (guess u v a 0) := by
    constructor
    · intro m hm
      rw [guess, ite_eq_left ⟨hu, hv, hm⟩]
    · intro m _ hm
      rw [guess, ite_eq_right (by omega)]
      exact Nat.zero_le _
  have hr : Legal u v a (value u v) :=
    ⟨real_follows hu hv a, fun m _ _ => within_moves u v m⟩
  exact hc.tail hu hv hg hr (Nat.le_refl _)

/-- Equal division inputs at matching offsets give equal guesses. -/
private theorem same_guess (hu : 0 < u) (hv : u < v)
    (hd : ∀ i, v ≤ i → i ≤ c → divValues u v (a+i) = divValues u v (b+i))
    (hi : i ≤ c) : guess u v a 0 (a+i) = guess u v b 0 (b+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    conv => lhs; rw [guess]
    conv => rhs; rw [guess]
    by_cases hm : v ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left (by omega),
        Nat.add_sub_assoc hm, Nat.add_sub_assoc hm,
        Nat.add_sub_assoc (show u ≤ i by omega), Nat.add_sub_assoc (show u ≤ i by omega),
        ih (i-v) (by omega) (by omega), ih (i-u) (by omega) (by omega), hd i hm hi]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A true value at a large enough heap is a function of the last
`c-v+1` division inputs if the game converges in `c` steps. -/
theorem determined (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hx : c ≤ x) (hy : c ≤ y)
    (hd : ∀ t ≤ c-v, divValues u v (x-t) = divValues u v (y-t)) :
    value u v x = value u v y := by
  have e : ∀ i, v ≤ i → i ≤ c →
      divValues u v (x-c+i) = divValues u v (y-c+i) := by
    intro i hi hic
    rw [show x-c+i = x-(c-i) by omega, show y-c+i = y-(c-i) by omega]
    exact hd (c-i) (by omega)
  have he := same_guess hu hv e (Nat.le_refl c)
  rwa [reset hu hv hc, reset hu hv hc, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy] at he

private theorem division_parts (u v : Nat) (hx : 0 < x) :
    divValues u v x =
      (if 2 ∣ x then [value u v (x/2)] else []) ++
      (if 3 ∣ x then [value u v (x/3)] else []) := by
  by_cases h₂ : 2 ∣ x <;> by_cases h₃ : 3 ∣ x <;>
    simp [divValues, divisions, hx, h₂, h₃]

/-- For an exact division the backward offset is divided with rounding
down. Congruence makes the move available at the same offsets. -/
theorem same_divisions (h₂ : x % 2 = y % 2) (h₃ : x % 3 = y % 3)
    (e₂ : Agree u v (x/2) (y/2) w) (e₃ : Agree u v (x/3) (y/3) w)
    (hx : r < x) (hy : r < y) (hr : r < 2*w) :
    divValues u v (x-r) = divValues u v (y-r) := by
  rw [division_parts u v (by omega : 0 < x-r), division_parts u v (by omega : 0 < y-r)]
  congr 1
  · by_cases h : 2 ∣ x-r
    · rw [ite_eq_left h, ite_eq_left (by omega),
        show (x-r)/2 = x/2-r/2 by omega, show (y-r)/2 = y/2-r/2 by omega,
        e₂ (r/2) (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · by_cases h : 3 ∣ x-r
    · rw [ite_eq_left h, ite_eq_left (by omega),
        show (x-r)/3 = x/3-r/3 by omega, show (y-r)/3 = y/3-r/3 by omega,
        e₃ (r/3) (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- One lift doubles the useful part of the width. The overlap
`c-v` stays fixed through every level of the recursion. -/
private theorem lift_agree (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hx : 2*c + 2*w ≤ x) (hy : 2*c + 2*w ≤ y)
    (h₂ : x % 2 = y % 2) (h₃ : x % 3 = y % 3)
    (e₂ : Agree u v (x/2) (y/2) (c-v+w)) (e₃ : Agree u v (x/3) (y/3) (c-v+w)) :
    Agree u v x y (c-v+2*w) := by
  intro r hr
  refine determined hu hv hc (by omega) (by omega) ?_
  intro t ht
  rw [Nat.sub_sub, Nat.sub_sub]
  exact same_divisions h₂ h₃ e₂ e₃ (by omega) (by omega) (by omega)

/-- All length-`k` paths lead to one of these `k+1` pairs of endpoints.
The list of values needed at each endpoint has length `c-v+1`. -/
def Leaves (u v c k x y : Nat) : Prop :=
  ∀ i j, i+j = k →
    Agree u v (x / (2^i * 3^j)) (y / (2^i * 3^j)) (c-v+1)

theorem Leaves.two (h : Leaves u v c (k+1) x y) :
    Leaves u v c k (x/2) (y/2) := by
  intro i j hij
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show 2 * (2^i * 3^j) = 2^(i+1) * 3^j by rw [Nat.pow_succ]; ac_rfl]
  exact h (i+1) j (by omega)

theorem Leaves.three (h : Leaves u v c (k+1) x y) :
    Leaves u v c k (x/3) (y/3) := by
  intro i j hij
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show 3 * (2^i * 3^j) = 2^i * 3^(j+1) by rw [Nat.pow_succ]; ac_rfl]
  exact h i (j+1) (by omega)

theorem reduce_phase {d : Nat} (hd : d ∣ 6)
    (h : x % 6^(k+1) = y % 6^(k+1)) :
    x % d = y % d ∧ x/d % 6^k = y/d % 6^k := by
  have hm : d * 6^k ∣ 6^(k+1) := by
    rw [Nat.pow_succ, Nat.mul_comm (6^k)]
    exact Nat.mul_dvd_mul_right hd _
  have e : x % (d * 6^k) = y % (d * 6^k) := by
    rw [← Nat.mod_mod_of_dvd x hm, ← Nat.mod_mod_of_dvd y hm, h]
  constructor
  · rw [← Nat.mod_mul_right_mod x d (6^k), ← Nat.mod_mul_right_mod y d (6^k), e]
  · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, e]

/-- Below this cutoff one may store the endpoint itself. -/
def cutoff (c k : Nat) : Nat := (2*c+1)*6^k

theorem cutoff_succ (c k : Nat) : cutoff c (k+1) = cutoff c k * 6 := by
  simp [cutoff, Nat.pow_succ, Nat.mul_assoc]

theorem cutoff_large (c k : Nat) : 2*c + 2^k ≤ cutoff c k := by
  induction k with
  | zero => simp [cutoff]
  | succ k ih => rw [cutoff_succ, Nat.pow_succ]; omega

/-- The reconstruction theorem. A block of exponentially growing length
is determined by a linear number of constant-length quotient blocks and
one residue. The bound `c` is a hypothesis, never an experimental input. -/
theorem reconstruct (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hx : cutoff c k ≤ x) (hy : cutoff c k ≤ y)
    (hp : x % 6^k = y % 6^k) (hl : Leaves u v c k x y) :
    Agree u v x y (c-v+2^k) := by
  induction k generalizing x y with
  | zero => simpa using hl 0 0 rfl
  | succ k ih =>
    obtain ⟨h₂, p₂⟩ := reduce_phase (by decide : 2 ∣ 6) hp
    obtain ⟨h₃, p₃⟩ := reduce_phase (by decide : 3 ∣ 6) hp
    have h := cutoff_large c (k+1)
    rw [cutoff_succ] at hx hy h
    rw [Nat.pow_succ, Nat.mul_comm (2^k)] at h ⊢
    exact lift_agree hu hv hc (by omega) (by omega) h₂ h₃
      (ih (by omega) (by omega) p₂ hl.two) (ih (by omega) (by omega) p₃ hl.three)

/-! ## Counting the possible data -/

theorem pair_lt {l h B M : Nat} (hl : l < B) (hh : h < M) :
    l + B*h < B*M := by
  have hs := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hh)
  rw [Nat.mul_succ] at hs
  omega

theorem pair_unique {l l' B h h' : Nat} (hl : l < B) (hl' : l' < B)
    (e : l + B*h = l' + B*h') : l = l' ∧ h = h' := by
  have eq := congrArg (fun n => n % B) e
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at eq
  exact ⟨eq, Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (by omega)⟩

/-- Positional encoding of a length-`n` string of digits in base `B`. -/
def pack (B : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + B * pack B f n

theorem pack_lt {B : Nat} {f : Nat → Nat} (h : ∀ i, f i < B) (n : Nat) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ, Nat.mul_comm (B^n)]
    exact pair_lt (h n) ih

theorem unpack {B n : Nat} {f g : Nat → Nat} (hf : ∀ i, f i < B)
    (hg : ∀ i, g i < B) (he : pack B f n = pack B g n) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pack, pack] at he
    obtain ⟨e, et⟩ := pair_unique (hf n) (hg n) he
    intro i hi
    by_cases h : i = n
    · exact h ▸ e
    · exact ih et i (by omega)

private def row (u v c k x i : Nat) : Nat :=
  pack 5 (fun r => value u v (x / (2^i * 3^(k-i)) - r)) (c-v+1)

private theorem row_lt (u v c k x i : Nat) :
    row u v c k x i < 5^(c-v+1) :=
  pack_lt (fun _ => digit_lt _ _ _) _

def phase (c k x : Nat) : Nat :=
  if x < cutoff c k then x else cutoff c k + x % 6^k

theorem phase_lt (c k x : Nat) : phase c k x < (2*c+2)*6^k := by
  rw [show (2*c+2)*6^k = cutoff c k + 6^k from Nat.succ_mul _ _]
  have h := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 6) : 0 < 6^k)
  unfold phase
  split <;> omega

/-- Record the small endpoint or phase, and one row for each count of
halvings. There is no dependence on the order of division moves. -/
def code (u v c k x : Nat) : Nat :=
  phase c k x + ((2*c+2)*6^k) * pack (5^(c-v+1)) (row u v c k x) (k+1)

/-- Number of available codes, including possible unused codes. -/
def volume (v c k : Nat) : Nat :=
  (2*c+2)*6^k * (5^(c-v+1))^(k+1)

theorem code_lt (u v c k x : Nat) : code u v c k x < volume v c k :=
  pair_lt (phase_lt c k x) (pack_lt (row_lt u v c k x) _)

theorem code_determines (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (he : code u v c k x = code u v c k y) :
    Agree u v x y (c-v+2^k) := by
  obtain ⟨hp, hl⟩ := pair_unique (phase_lt c k x) (phase_lt c k y) he
  unfold phase at hp
  split at hp <;> split at hp
  · rw [hp]
    exact fun _ _ => rfl
  · omega
  · omega
  · refine reconstruct hu hv hc (by omega) (by omega) (by omega) ?_
    intro i j hij
    have hr := unpack (row_lt u v c k x) (row_lt u v c k y) hl i (by omega)
    unfold row at hr
    rw [show k-i = j by omega] at hr
    exact unpack (fun _ => digit_lt _ _ _) (fun _ => digit_lt _ _ _) hr

/-! ## The number of distinct factors -/

/-- Ordinary forward blocks, identified by their base-5 encodings.
The length `L` is fixed, so a leading zero is unambiguous. -/
def blockId (u v L a : Nat) : Nat :=
  pack 5 (fun i => value u v (a+i)) L

theorem blockId_eq_iff {L : Nat} :
    blockId u v L a = blockId u v L b ↔
      ∀ i < L, value u v (a+i) = value u v (b+i) := by
  constructor
  · exact unpack (fun _ => digit_lt _ _ _) (fun _ => digit_lt _ _ _)
  · intro h
    induction L with
    | zero => rfl
    | succ L ih =>
      have e := ih (fun i hi => h i (by omega))
      unfold blockId at e ⊢
      rw [pack, pack, h L (by omega), e]

/-- The list contains exactly the identifiers that occur in the infinite
true sequence. This definition uses classical logic to test occurrence. -/
noncomputable def dictionary (u v L : Nat) : List Nat := by
  classical
  exact (List.range (5^L)).filter fun z => decide (∃ a, blockId u v L a = z)

theorem mem_dictionary {L z : Nat} :
    z ∈ dictionary u v L ↔ ∃ a, blockId u v L a = z := by
  classical
  rw [dictionary, List.mem_filter, List.mem_range, decide_eq_true_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, rfl⟩ := h
  exact pack_lt (fun i => digit_lt u v (a+i)) _

theorem dictionary_nodup (u v L : Nat) : (dictionary u v L).Nodup := by
  unfold dictionary
  exact List.filter_sublist.nodup List.nodup_range

/-- Factor complexity `p(L)` of the true sequence, counting each
length-`L` block only once, regardless of its starting position. -/
noncomputable def factorCount (u v L : Nat) : Nat :=
  (dictionary u v L).length

/-- A bounded encoding of starts gives a bound on factor complexity
whenever starts sharing a code have the same factor. -/
theorem count_by_codes {L B : Nat} (key : Nat → Nat)
    (hb : ∀ a, key a < B)
    (he : ∀ a b, key a = key b → blockId u v L a = blockId u v L b) :
    factorCount u v L ≤ B := by
  classical
  let pick (z : Nat) : Nat := if h : ∃ a, key a = z then Classical.choose h else 0
  have hp (a : Nat) : key (pick (key a)) = key a := by
    have hw : ∃ t, key t = key a := ⟨a, rfl⟩
    simp only [pick, dite_eq_left hw]
    exact Classical.choose_spec hw
  have hsub : dictionary u v L ⊆ (List.range B).map (fun z => blockId u v L (pick z)) := by
    intro z hz
    obtain ⟨a, rfl⟩ := mem_dictionary.mp hz
    exact List.mem_map.mpr ⟨key a, List.mem_range.mpr (hb a), he _ _ (hp a)⟩
  simpa [factorCount] using (dictionary_nodup u v L).length_le_of_subset hsub

/-- Explicit bound at any division depth that covers the desired length. -/
theorem count_le_volume {L : Nat} (hu : 0 < u) (hv : u < v)
    (hc : PaperBound u v c) (hL : L ≤ c-v+2^k) :
    factorCount u v L ≤ volume v c k := by
  apply count_by_codes (fun a => code u v c k (a+L-1)) (fun _ => code_lt _ _ _ _ _)
  intro a b he
  apply blockId_eq_iff.mpr
  intro i hi
  have h := code_determines hu hv hc he (L-1-i) (by omega)
  rwa [show a+L-1-(L-1-i) = a+i by omega,
    show b+L-1-(L-1-i) = b+i by omega] at h

/-! ## Polynomial growth -/

/-- Cost of one more level: six phase choices and one extra quotient block. -/
def growth (v c : Nat) : Nat := 6 * 5^(c-v+1)

/-- A convenient constant in the polynomial bound. -/
def coefficient (v c : Nat) : Nat := (2*c+2) * 5^(c-v+1) * growth v c

/-- The logarithmic size of the cost of a level. -/
def degree (v c : Nat) : Nat := (growth v c).log2 + 1

private theorem volume_succ (v c k : Nat) :
    volume v c (k+1) = coefficient v c * (growth v c)^k := by
  unfold volume coefficient growth
  rw [Nat.mul_pow, Nat.pow_succ 6 k, Nat.pow_succ (5^(c-v+1)) (k+1),
    Nat.pow_succ (5^(c-v+1)) k]
  ac_rfl

/-- An explicit polynomial bound, valid even for blocks of length one. -/
theorem polynomial {L : Nat} (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hL : 0 < L) :
    factorCount u v L ≤ coefficient v c * L ^ degree v c := by
  have hw : L < 2^(L.log2+1) := Nat.lt_log2_self
  have hp : growth v c ≤ 2^degree v c := Nat.le_of_lt Nat.lt_log2_self
  apply Nat.le_trans (count_le_volume (k := L.log2+1) hu hv hc (by omega))
  rw [volume_succ]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_left hp L.log2)
  rw [← Nat.pow_mul, Nat.mul_comm (degree v c), Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

/-- A coefficient-free form for all `L ≥ 2`. In particular, superpolynomial
factor complexity would rule out a finite uniform convergence bound. -/
theorem polynomial_growth (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c) :
    ∃ K : Nat, ∀ L : Nat, 2 ≤ L → factorCount u v L ≤ L^K := by
  refine ⟨(coefficient v c).log2 + 1 + degree v c, ?_⟩
  intro L hL
  rw [Nat.pow_add]
  have h : coefficient v c ≤ 2^((coefficient v c).log2 + 1) :=
    Nat.le_of_lt Nat.lt_log2_self
  exact Nat.le_trans (polynomial hu hv hc (by omega : 0 < L))
    (Nat.mul_le_mul_right _ (Nat.le_trans h (Nat.pow_le_pow_left hL _)))

/-- A necessary condition phrased as an obstruction, independent of `c`. -/
theorem no_bound_of_superpolynomial (hu : 0 < u) (hv : u < v)
    (h : ∀ K : Nat, ∃ L : Nat, 2 ≤ L ∧ L^K < factorCount u v L) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c, hc⟩
  obtain ⟨K, hK⟩ := polynomial_growth hu hv hc
  obtain ⟨L, hL, hbig⟩ := h K
  exact Nat.not_lt_of_ge (hK L hL) hbig

end IMark.Long.Complexity
