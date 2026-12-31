import IMark.Research.Complexity
import IMark.PairFormula

/-!
# Quadratic factor complexity for a convergent game

For subtraction by 1 or 2 and exact division by 2 or 3, the true
Sprague–Grundy sequence has quadratically many length-`L` factors.

Yining Hu, *Subword Complexity and (non)-automaticity of certain
completely multiplicative functions*, arXiv:1605.09403, Theorem 4,
gives quadratic complexity for the parity of the sum of the 2-adic
and 3-adic valuations. The game has two exceptional cores, 5 and 11,
and a short irregular prefix. We prove both bounds directly for the
game, including those exceptions, using `IMark.Pair.bit`.
-/

namespace IMark.Long.Complexity.PairExample

open IMark.Pair (bit double triple)

variable {x y z n L i j k d : Nat}

theorem swap_mex (a b : Nat) (xs : List Nat) :
    mex (a :: b :: xs) = mex (b :: a :: xs) := by
  have mem (k : Nat) : k ∈ a :: b :: xs ↔ k ∈ b :: a :: xs := by
    simp only [List.mem_cons, or_left_comm]
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro h
    exact mex_not_mem _ ((mem _).mp (mem_of_lt_mex (Nat.lt_of_not_ge h)))
  · apply Classical.byContradiction
    intro h
    exact mex_not_mem _ ((mem _).mpr (mem_of_lt_mex (Nat.lt_of_not_ge h)))

/-- The two models use opposite orders for the subtraction moves. -/
theorem formula (x : Nat) : value 1 2 x = IMark.Pair.value x := by
  apply IMark.Pair.formula
  intro m
  rw [value_eq]
  match m with
  | 0 => rfl
  | 1 => rfl
  | m+2 =>
    simp [moves, IMark.moves, IMark.Pair.moves]
    exact swap_mex _ _ _

private theorem core (h : 12 ≤ x) (h₂ : ¬ 2 ∣ x) (h₃ : ¬ 3 ∣ x) : bit x = false := by
  rw [bit]
  simp [h₂, h₃, show x ≠ 0 by omega, show x ≠ 5 by omega, show x ≠ 11 by omega]

private theorem twice_core (h : 24 ≤ x) (h₂ : x % 4 = 2) (h₃ : ¬ 3 ∣ x) :
    bit x = true := by
  have t := double (t := x/2) (by omega)
  rw [show 2*(x/2) = x by omega, core (x := x/2) (by omega) (by omega) (by omega)] at t
  exact t

private theorem thrice_core (h : 36 ≤ x) (h₂ : ¬ 2 ∣ x) (h₃ : x % 9 = 3) :
    bit x = true := by
  have t := triple (t := x/3) (by omega)
  rw [show 3*(x/3) = x by omega, core (x := x/3) (by omega) (by omega) (by omega)] at t
  exact t

/-- Equality of length-`n` blocks of the bit sequence in the formula. -/
def Same (x y n : Nat) : Prop := ∀ r < n, bit (x+r) = bit (y+r)

/-- One can read the parity of any sufficiently large start from 12 bits.
Among three offsets forcing precisely one factor of 2, at most one is
forbidden on each side by a multiple of 3. -/
theorem Same.parity (e : Same x y n) (hx : 24 ≤ x) (hy : 12 ≤ y) (hn : 12 ≤ n) :
    x % 2 = y % 2 := by
  apply Classical.byContradiction
  intro h
  have bad (r : Nat) (hr : r < 12) (hrx : (x+r)%4 = 2) :
      3 ∣ x+r ∨ 3 ∣ y+r := by
    apply Classical.byContradiction
    intro he
    have t := e r (by omega)
    rw [twice_core (by omega) hrx (by omega), core (by omega) (by omega) (by omega)] at t
    contradiction
  let r := (6 - x%4)%4
  have h₀ : (x+r)%4 = 2 := by unfold r; omega
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have t₀ := bad r (by omega) h₀
  have t₁ := bad (r+4) (by omega) (by omega)
  have t₂ := bad (r+8) (by omega) (by omega)
  omega

/-- After parity is known, 18 bits distinguish different residues modulo
three by placing exactly one factor of 3 at an odd position. -/
theorem Same.mod_three (e : Same x y n) (hx : 36 ≤ x) (hy : 12 ≤ y) (hn : 18 ≤ n) :
    x % 3 = y % 3 := by
  have h₂ := e.parity (by omega) hy (by omega)
  apply Classical.byContradiction
  intro h
  have bad (r : Nat) (hr : r < 18) (hrx : (x+r)%9 = 3) : 2 ∣ x+r := by
    apply Classical.byContradiction
    intro he
    have t := e r (by omega)
    rw [thrice_core (by omega) he hrx, core (by omega) (by omega) (by omega)] at t
    contradiction
  let r := (12 - x%9)%9
  have h₀ : (x+r)%9 = 3 := by unfold r; omega
  have hr : r < 9 := Nat.mod_lt _ (by decide)
  have t₀ := bad r (by omega) h₀
  have t₁ := bad (r+9) (by omega) (by omega)
  omega

private theorem down_two (e : Same x y (2*n)) (hx : 0 < x) (hy : 0 < y)
    (h : x%2 = y%2) : Same ((x+1)/2) ((y+1)/2) n := by
  intro r hr
  let z := 2*((x+1)/2+r) - x
  have t := e z (by unfold z; omega)
  rw [show x+z = 2*((x+1)/2+r) by unfold z; omega,
    show y+z = 2*((y+1)/2+r) by unfold z; omega,
    double (by omega), double (by omega)] at t
  simpa using t

private theorem down_three (e : Same x y (3*n)) (hx : 0 < x) (hy : 0 < y)
    (h : x%3 = y%3) : Same ((x+2)/3) ((y+2)/3) n := by
  intro r hr
  let z := 3*((x+2)/3+r) - x
  have t := e z (by unfold z; omega)
  rw [show x+z = 3*((x+2)/3+r) by unfold z; omega,
    show y+z = 3*((y+2)/3+r) by unfold z; omega,
    triple (by omega), triple (by omega)] at t
  simpa using t

/-- Equal blocks force agreement of the low digits of the two starts
in each base, with a number of digits logarithmic in the block length. -/
theorem Same.alignment (hd : d = 2 ∨ d = 3) (hx : 36*d^k ≤ x) (hy : 36*d^k ≤ y)
    (e : Same x y (18*d^k)) : d^k ∣ y-x := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have hp : 0 < d^k := Nat.pow_pos (by omega)
    rw [Nat.pow_succ] at hx hy e ⊢
    rcases hd with rfl | rfl
    · have h := e.parity (by omega) (by omega) (by omega)
      rw [show 18*(2^k*2) = 2*(18*2^k) by omega] at e
      have q := ih (by omega) (by omega) (down_two e (by omega) (by omega) h)
      rw [show y-x = ((y+1)/2 - (x+1)/2)*2 by omega]
      exact Nat.mul_dvd_mul_right q _
    · have h := e.mod_three (by omega) (by omega) (by omega)
      rw [show 18*(3^k*3) = 3*(18*3^k) by omega] at e
      have q := ih (by omega) (by omega) (down_three e (by omega) (by omega) h)
      rw [show y-x = ((y+2)/3 - (x+2)/3)*3 by omega]
      exact Nat.mul_dvd_mul_right q _

private theorem power_near (hd : 1 < d) (hn : 0 < n) : ∃ k, n ≤ d^k ∧ d^k ≤ d*n := by
  suffices h : ∀ j, n ≤ d^j → ∃ k, n ≤ d^k ∧ d^k ≤ d*n from
    h n (Nat.le_of_lt (Nat.lt_pow_self hd))
  intro j
  induction j with
  | zero =>
    intro h
    exact ⟨0, h, Nat.le_trans (by simpa) (Nat.le_mul_of_pos_left n (by omega))⟩
  | succ j ih =>
    intro h
    by_cases h' : n ≤ d^j
    · exact ih h'
    · refine ⟨j+1, h, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)

/-- Separation of identical bit blocks away from the irregular prefix. -/
theorem Same.separation (hn : 0 < n) (hx : 108*n ≤ x) (hy : x < y)
    (e : Same x y (54*n)) : n^2 ≤ y-x := by
  obtain ⟨i, hi, hi'⟩ := power_near (by decide : 1 < 2) hn
  obtain ⟨j, hj, hj'⟩ := power_near (by decide : 1 < 3) hn
  have h₂ : 2^i ∣ y-x :=
    Same.alignment (Or.inl rfl) (by omega) (by omega) (fun _ h => e _ (by omega))
  have h₃ : 3^j ∣ y-x :=
    Same.alignment (Or.inr rfl) (by omega) (by omega) (fun _ h => e _ (by omega))
  have hs := ((by decide : Nat.Coprime 2 3).pow i j).mul_dvd_of_dvd_of_dvd h₂ h₃
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul hi hj) (Nat.le_of_dvd (by omega) hs)

/-- Reading every third value of a sufficiently late block recovers bits. -/
theorem same_of_equal_blocks (hx : 5 ≤ x) (hy : 5 ≤ y) (hL : 3*n ≤ L)
    (he : blockId 1 2 L (3*x) = blockId 1 2 L (3*y)) : Same x y n := by
  intro r hr
  have ht := blockId_eq_iff.mp he (3*r) (by omega)
  rw [formula, formula, IMark.Pair.high (by omega) (by omega),
    IMark.Pair.high (by omega) (by omega),
    show (3*x+3*r)/3 = x+r by omega, show (3*y+3*r)/3 = y+r by omega] at ht
  cases hx' : bit (x+r) <;> cases hy' : bit (y+r) <;> simp_all

/-- For every `n`, the blocks starting at `3*(108*n + i)` with
`0 ≤ i < n²` are already distinct at length `162*n`. -/
theorem many_blocks (h : 162*n ≤ L) : n^2 ≤ factorCount 1 2 L := by
  by_cases hn : n = 0
  · simp [hn]
  let f (i : Nat) := blockId 1 2 L (3*(108*n+i))
  have nd : ((List.range (n^2)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at hi hj
    intro he
    have e : Same (108*n+i) (108*n+j) (54*n) :=
      same_of_equal_blocks (by omega) (by omega) (by omega) he
    have := e.separation (by omega) (by omega) (by omega)
    omega
  have hs : (List.range (n^2)).map f ⊆ dictionary 1 2 L := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact mem_dictionary.mpr ⟨3*(108*n+i), rfl⟩
  simpa [factorCount] using nd.length_le_of_subset hs

/-- Quadratic lower bound with an explicit constant. -/
theorem quadratic_lower (L : Nat) : L^2 ≤ 324^2 * factorCount 1 2 L := by
  by_cases h : 162 ≤ L
  · have hz : L ≤ 324 * (L/162) := by omega
    have hsq := Nat.pow_le_pow_left hz 2
    rw [Nat.mul_pow] at hsq
    exact Nat.le_trans hsq (Nat.mul_le_mul_left _ (many_blocks (by omega)))
  · have h₁ : 1 ≤ factorCount 1 2 L := by
      have hmem : blockId 1 2 L 0 ∈ dictionary 1 2 L := mem_dictionary.mpr ⟨0, rfl⟩
      exact List.length_pos_of_mem hmem
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega : L ≤ 324) 2)
      (Nat.le_mul_of_pos_right _ h₁)

/-! ## Quadratic upper bound -/

private theorem reduce_mod {m : Nat} (h : x%(d*m) = y%(d*m)) :
    (d ∣ x ↔ d ∣ y) ∧ x/d%m = y/d%m := by
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_mul_right_mod x d m, ← Nat.mod_mul_right_mod y d m, h]
  · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, h]

/-- Away from high powers of either prime, all factors of 2 and 3 that
are removed lie inside the modulus. A sufficiently large start prevents
the remaining core from being either 5 or 11. -/
theorem stable (hx : 12*(2^i*3^j) ≤ x) (hy : 12*(2^i*3^j) ≤ y)
    (hp : x%(2^i*3^j) = y%(2^i*3^j)) (ha : ¬ 2^i ∣ x) (hb : ¬ 3^j ∣ x) :
    bit x = bit y := by
  induction x using Nat.strongRecOn generalizing i j y with
  | ind x ih =>
    cases i with
    | zero => simp at ha
    | succ i =>
      cases j with
      | zero => simp at hb
      | succ j =>
        have hpos : 0 < 2^(i+1)*3^(j+1) :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have de₂ : 2^(i+1)*3^(j+1) = 2*(2^i*3^(j+1)) := by
          rw [Nat.pow_succ 2]; ac_rfl
        have de₃ : 2^(i+1)*3^(j+1) = 3*(2^(i+1)*3^j) := by
          rw [Nat.pow_succ 3]; ac_rfl
        have hf₂ := reduce_mod (d := 2) (m := 2^i*3^(j+1)) (x := x) (y := y)
          (by rwa [← de₂])
        have hf₃ := reduce_mod (d := 3) (m := 2^(i+1)*3^j) (x := x) (y := y)
          (by rwa [← de₃])
        by_cases h₂ : 2 ∣ x
        · have h₁ : ¬ 2^i ∣ x/2 := by
            intro h
            apply ha
            rw [Nat.pow_succ, ← Nat.div_mul_cancel h₂]
            exact Nat.mul_dvd_mul_right h _
          have h₂' : ¬ 3^(j+1) ∣ x/2 := by
            intro h
            apply hb
            rw [← Nat.div_mul_cancel h₂]
            exact Nat.dvd_mul_right_of_dvd h _
          rw [de₂] at hx hy hpos
          have e := ih (x/2) (by omega) (by omega) (by omega) hf₂.2 h₁ h₂'
          have tx := double (t := x/2) (by omega)
          have ty := double (t := y/2) (by omega)
          rw [Nat.mul_div_cancel' h₂] at tx
          rw [Nat.mul_div_cancel' (hf₂.1.mp h₂)] at ty
          rw [tx, ty, e]
        by_cases h₃ : 3 ∣ x
        · have h₁ : ¬ 2^(i+1) ∣ x/3 := by
            intro h
            apply ha
            rw [← Nat.div_mul_cancel h₃]
            exact Nat.dvd_mul_right_of_dvd h _
          have h₂' : ¬ 3^j ∣ x/3 := by
            intro h
            apply hb
            rw [Nat.pow_succ, ← Nat.div_mul_cancel h₃]
            exact Nat.mul_dvd_mul_right h _
          rw [de₃] at hx hy hpos
          have e := ih (x/3) (by omega) (by omega) (by omega) hf₃.2 h₁ h₂'
          have tx := triple (t := x/3) (by omega)
          have ty := triple (t := y/3) (by omega)
          rw [Nat.mul_div_cancel' h₃] at tx
          rw [Nat.mul_div_cancel' (hf₃.1.mp h₃)] at ty
          rw [tx, ty, e]
        rw [core (by omega) h₂ h₃,
          core (by omega) (fun h => h₂ (hf₂.1.mpr h)) (fun h => h₃ (hf₃.1.mpr h))]

private theorem stable_value (hx : 36*(2^i*3^j) ≤ x) (hy : 36*(2^i*3^j) ≤ y)
    (hp : x%(3*(2^i*3^j)) = y%(3*(2^i*3^j))) (ha : ¬ 2^i ∣ x) (hb : ¬ 3^j ∣ x) :
    value 1 2 x = value 1 2 y := by
  have hpos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨hdiv, hmod⟩ := reduce_mod hp
  rw [formula, formula]
  by_cases h : 3 ∣ x
  · have h₁ : ¬ 2^i ∣ x/3 := by
      intro e
      apply ha
      rw [← Nat.div_mul_cancel h]
      exact Nat.dvd_mul_right_of_dvd e _
    have h₂ : ¬ 3^j ∣ x/3 := by
      intro e
      apply hb
      rw [← Nat.div_mul_cancel h]
      exact Nat.dvd_mul_right_of_dvd e _
    rw [IMark.Pair.high (by omega) h, IMark.Pair.high (by omega) (hdiv.mp h),
      stable (by omega) (by omega) hmod h₁ h₂]
  · have h₃ : x%3 = y%3 := by
      rw [← Nat.mod_mul_right_mod x 3 (2^i*3^j), ← Nat.mod_mul_right_mod y 3 (2^i*3^j), hp]
    rw [IMark.Pair.low (by omega) h, IMark.Pair.low (by omega) (fun t => h (hdiv.mpr t)), h₃]

/-- Offset of the next multiple, possibly zero. -/
private def gap (d x : Nat) : Nat := if x%d = 0 then 0 else d - x%d

private theorem gap_eq (hi : i < d) (hd : d ∣ x+i) : gap d x = i := by
  have hm := Nat.mod_lt x (by omega : 0 < d)
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod] at hd
  unfold gap
  by_cases h : x%d+i < d
  · rw [Nat.mod_eq_of_lt h] at hd
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : d ≤ x%d+i), Nat.mod_eq_of_lt (by omega)] at hd
    split <;> omega

private def sample (d x : Nat) : Nat := value 1 2 (x + gap d x)

private theorem from_sample {m : Nat} (hd : d ∣ m) (hp : x%m = y%m)
    (e : sample d x = sample d y) (hi : i < d) (ha : d ∣ x+i) :
    value 1 2 (x+i) = value 1 2 (y+i) := by
  have hres : x%d = y%d := by
    rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, hp]
  have hg : gap d y = gap d x := by simp [gap, hres]
  unfold sample at e
  rwa [hg, gap_eq hi ha] at e

private def startCode (m x : Nat) : Nat := if x < 36*m then x else 36*m + x%(3*m)

private theorem startCode_lt {m : Nat} (hm : 0 < m) (x : Nat) :
    startCode m x < 39*m := by
  have h := Nat.mod_lt x (by omega : 0 < 3*m)
  unfold startCode
  split <;> omega

/-- Store a residue modulo `3*P*Q` and two samples. Each power covers
at most one multiple within the block. Small starts are recorded in full. -/
def key (P Q x : Nat) : Nat :=
  startCode (P*Q) x + 39*(P*Q) * (sample P x + 5 * sample Q x)

private theorem key_lt {P Q : Nat} (hp : 0 < P) (hq : 0 < Q) (x : Nat) :
    key P Q x < 39*(P*Q)*(5*5) :=
  pair_lt (startCode_lt (Nat.mul_pos hp hq) x)
    (pair_lt (digit_lt _ _ _) (digit_lt _ _ _))

theorem key_determines (hP : L ≤ 2^i) (hQ : L ≤ 3^j)
    (he : key (2^i) (3^j) x = key (2^i) (3^j) y) :
    blockId 1 2 L x = blockId 1 2 L y := by
  have hpos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨hp, hs⟩ := pair_unique (startCode_lt hpos x) (startCode_lt hpos y) he
  obtain ⟨s₂, s₃⟩ := pair_unique
    (show sample (2^i) x < 5 from digit_lt _ _ _)
    (show sample (2^i) y < 5 from digit_lt _ _ _) hs
  unfold startCode at hp
  split at hp <;> split at hp
  · rw [hp]
  · omega
  · omega
  · have hres : x%(3*(2^i*3^j)) = y%(3*(2^i*3^j)) := by omega
    apply blockId_eq_iff.mpr
    intro r hr
    by_cases h₂ : 2^i ∣ x+r
    · exact from_sample (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
        hres s₂ (by omega) h₂
    by_cases h₃ : 3^j ∣ x+r
    · exact from_sample (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _)
        hres s₃ (by omega) h₃
    refine stable_value (by omega) (by omega) ?_ h₂ h₃
    rw [Nat.add_mod, Nat.add_mod y, hres]

/-- Quadratic upper bound, uniform in every positive length. -/
theorem quadratic_upper (hL : 0 < L) : factorCount 1 2 L ≤ 5850 * L^2 := by
  obtain ⟨i, hi, hi'⟩ := power_near (by decide : 1 < 2) hL
  obtain ⟨j, hj, hj'⟩ := power_near (by decide : 1 < 3) hL
  have h := count_by_codes (key (2^i) (3^j)) (key_lt (by omega) (by omega))
    (fun _ _ => key_determines hi hj)
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_right (5*5) (Nat.mul_le_mul_left 39 (Nat.mul_le_mul hi' hj')))
  rw [Nat.pow_two, show 5850 = 39*(2*3)*(5*5) by decide]
  exact Nat.le_of_eq (by ac_rfl)

/-- The true sequence of the convergent game `{1,2}/{2,3}` has
`Θ(L²)` factor complexity. Both constants are explicit. -/
theorem quadratic (hL : 0 < L) :
    L^2 ≤ 324^2 * factorCount 1 2 L ∧ factorCount 1 2 L ≤ 5850 * L^2 :=
  ⟨quadratic_lower L, quadratic_upper hL⟩

end IMark.Long.Complexity.PairExample
