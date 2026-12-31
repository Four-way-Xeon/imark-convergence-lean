import IMark.Research.Grid

/-!
# A uniform lower density along every progression of multiples

A bounded convergence delay forces a zero in a fixed rectangular set of
multipliers, for every positive starting integer. To count distinct zeros,
use starts coprime to 6. Their products with powers of 2 and 3 are distinct
because stripping off the powers recovers the start. This argument uses the
finite exact grids directly, so no one-step hypothesis on the multiplicative
closure is required.
-/

namespace IMark.Long.MultipleDensity

open Grid

variable {u v T c k i j a b n m x y N : Nat}

/-- Every positive `x` has a zero among `x·2^i·3^j` with `0 ≤ i,j ≤ k`. -/
def Covered (u v k : Nat) : Prop :=
  ∀ x, 0 < x → ∃ i ≤ k, ∃ j ≤ k, value u v (x * (2^i*3^j)) = 0

private theorem quotient (x : Nat) (hi : i ≤ k) (hj : j ≤ k) :
    x * 6^k / 2^i / 3^j = x * (2^(k-i)*3^(k-j)) := by
  have h : x * 6^k = x * (2^(k-i)*3^(k-j)) * (2^i*3^j) := by
    calc
      x * 6^k = x * (2^k * 3^k) := by rw [← Nat.mul_pow]
      _ = x * (2^(k-i)*2^i * (3^(k-j)*3^j)) := by
        rw [← Nat.pow_add, ← Nat.pow_add, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
      _ = _ := by ac_rfl
  rw [Nat.div_div_eq_div_mul, h, Nat.mul_div_cancel _ (Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))]

/-- A rectangular cover exists precisely when the unbounded-depth
obstruction fails. This equivalence uses only the quotient geometry. -/
theorem covered_iff : (∃ k, Covered u v k) ↔ ¬ Deep u v := by
  constructor
  · rintro ⟨k, h⟩ hdeep
    obtain ⟨n, hn, hd, hc⟩ := hdeep (k+k)
    have ht := Nat.dvd_trans (Nat.pow_dvd_pow 6 (show k ≤ k+k by omega)) hd
    obtain ⟨x, hx⟩ := ht
    rw [Nat.mul_comm] at hx
    have hpos : 0 < x := by
      apply Classical.byContradiction
      intro he
      rw [show x = 0 by omega, Nat.zero_mul] at hx
      omega
    obtain ⟨i, hi, j, hj, hz⟩ := h x hpos
    have en := hc (k-i) (k-j) (by omega)
    rw [hx, quotient x (by omega) (by omega),
      show k-(k-i) = i by omega, show k-(k-j) = j by omega] at en
    exact en hz
  · intro h
    obtain ⟨k, hk⟩ := Classical.not_forall.mp h
    refine ⟨k, ?_⟩
    intro x hx
    apply Classical.byContradiction
    intro he
    apply hk
    refine ⟨x*6^k, Nat.mul_pos hx (Nat.pow_pos (by decide)), Nat.dvd_mul_left _ _, ?_⟩
    intro i j hij hz
    rw [quotient x (by omega) (by omega)] at hz
    exact he ⟨k-i, by omega, k-j, by omega, hz⟩

theorem covered_of_bound (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hc : PaperBound u v c) : ∃ k, Covered u v k :=
  covered_iff.mpr (fun h => no_bound hu hv hp h ⟨c, hc⟩)

/-- Zero-valued heaps among `T,2T,...,N*T`, indexed by their multipliers. -/
def indices (u v T N : Nat) : List Nat :=
  (List.range (N+1)).filter fun n => decide (0 < n ∧ value u v (T*n) = 0)

def tally (u v T N : Nat) : Nat := (indices u v T N).length

theorem mem_indices : n ∈ indices u v T N ↔ n ≤ N ∧ 0 < n ∧ value u v (T*n) = 0 := by
  simp [indices, Nat.lt_succ_iff]

/-- The numbers 1,5,7,11,... in increasing order. -/
private def unit (i : Nat) := 3*i + 1 + i%2

private theorem unit_pos (i : Nat) : 0 < unit i := by unfold unit; omega

private theorem unit_coprime (i : Nat) : Nat.Coprime (unit i) 6 := by
  have he : unit i % 6 = 1 ∨ unit i % 6 = 5 := by unfold unit; omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases he with h | h <;> rw [h] <;> decide

private theorem unit_cancel (ha : a ∣ 6^k) (hb : b ∣ 6^k)
    (h : unit i * a = unit j * b) : i = j := by
  have h₁ : unit i ∣ unit j := by
    apply (Nat.Coprime.coprime_dvd_right hb ((unit_coprime i).pow_right k)).dvd_of_dvd_mul_right
    rw [← h]
    exact Nat.dvd_mul_right _ _
  have h₂ : unit j ∣ unit i := by
    apply (Nat.Coprime.coprime_dvd_right ha ((unit_coprime j).pow_right k)).dvd_of_dvd_mul_right
    rw [h]
    exact Nat.dvd_mul_right _ _
  have he := Nat.dvd_antisymm h₁ h₂
  unfold unit at he
  omega

/-- A rectangle can use different depths for the two prime factors. -/
def RectCover (u v a b : Nat) : Prop :=
  ∀ x, 0 < x → ∃ i ≤ a, ∃ j ≤ b, value u v (x * (2^i*3^j)) = 0

/-- A single multiplier cover works simultaneously for every positive
step `T`. The chosen multipliers lie in disjoint 2,3-smooth orbits. -/
theorem RectCover.density (h : RectCover u v a b) (hT : 0 < T) (N : Nat) :
    (N / (2^a*3^b) + 1) / 3 ≤ tally u v T N := by
  have smooth : 2^a*3^b ∣ 6^(a+b) := by
    rw [show 6^(a+b) = 2^(a+b)*3^(a+b) from Nat.mul_pow 2 3 _]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  have ex (r : Nat) : ∃ d, d ∣ 2^a*3^b ∧ 0 < d ∧ value u v (T*(unit r*d)) = 0 := by
    obtain ⟨i, hi, j, hj, hz⟩ := h (T*unit r) (Nat.mul_pos hT (unit_pos r))
    refine ⟨2^i*3^j, ?_, Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)), ?_⟩
    · exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ hi) (Nat.pow_dvd_pow _ hj)
    · rwa [← Nat.mul_assoc]
  let d (i : Nat) := Classical.choose (ex i)
  have spec (i : Nat) : d i ∣ 2^a*3^b ∧ 0 < d i ∧ value u v (T*(unit i*d i)) = 0 :=
    Classical.choose_spec (ex i)
  let base := (N / (2^a*3^b) + 1) / 3
  let f (i : Nat) := unit i * d i
  have nd : ((List.range base).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_map, List.getElem_range]
    exact fun he => Nat.ne_of_lt hij (unit_cancel
      (Nat.dvd_trans (spec i).1 smooth) (Nat.dvd_trans (spec j).1 smooth) he)
  have sub : (List.range base).map f ⊆ indices u v T N := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    have hs := spec r
    apply mem_indices.mpr
    refine ⟨?_, Nat.mul_pos (unit_pos r) hs.2.1, hs.2.2⟩
    have h₁ := List.mem_range.mp hr
    have h₂ : unit r ≤ N / (2^a*3^b) := by unfold base at h₁; unfold unit; omega
    have hp : 0 < 2^a*3^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    exact Nat.le_trans (Nat.mul_le_mul h₂ (Nat.le_of_dvd hp hs.1))
      (Nat.div_mul_le_self _ _)
  simpa [tally, base] using nd.length_le_of_subset sub

theorem Covered.density (h : Covered u v k) (hT : 0 < T) (N : Nat) :
    (N / 6^k + 1) / 3 ≤ tally u v T N := by
  rw [show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k]
  exact RectCover.density (a := k) (b := k) h hT N

/-- A uniform bound implies positive lower density of zeros with the
same denominator for every sequence of positive multiples. -/
theorem uniform_density (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hc : PaperBound u v c) :
    ∃ B, 0 < B ∧ ∀ T, 0 < T → ∀ N, N / B ≤ tally u v T N := by
  obtain ⟨k, hk⟩ := covered_of_bound hu hv hp hc
  refine ⟨6^k*3, Nat.mul_pos (Nat.pow_pos (by decide)) (by decide), ?_⟩
  intro T hT N
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.le_trans (Nat.div_le_div_right (Nat.le_succ _)) (hk.density hT N)

private theorem size_at_scale (hk : 2 ≤ k) : radius k * 5 + 4 ≤ 6^k + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 6^1 ≤ 6^(2+t) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.add_assoc 2 t 1, Nat.pow_succ, radius]
    omega

/-- For the two starred rows a depth controlled by `log₂ c` suffices. -/
theorem explicit_cover (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) : Covered u v (c.log2+1) := by
  let k := c.log2+1
  have hvc := hc.1
  have hk : 2 ≤ k := by
    have hlog : 1 ≤ c.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    unfold k
    omega
  have ht : c < radius k * (u+v) + v := by
    have hr := radius_eq k
    rw [Nat.pow_succ] at hr
    have hn : c < 2^k := Nat.lt_log2_self
    rw [h5]
    omega
  intro x hx
  have hs : radius k * (u+v) + v ≤ x*6^k + 1 := by
    have hp := size_at_scale hk
    have he := Nat.le_mul_of_pos_left (6^k) hx
    rw [h5]
    omega
  obtain ⟨i, j, hij, hz⟩ :=
    Grid.cover hu hv (by rw [h5]; exact good_five) hc (Nat.dvd_mul_left _ _) hs ht
  rw [quotient x (by omega) (by omega)] at hz
  exact ⟨k-i, by omega, k-j, by omega, hz⟩

/-- An all-prefix lower bound for the two games, using only integers. -/
theorem explicit_density (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) (hT : 0 < T) (N : Nat) :
    N / (18*c^3) ≤ tally u v T N := by
  have hvc := hc.1
  have hsc : 6^(c.log2+1) ≤ 6*c^3 := by
    rw [Nat.pow_succ, Nat.mul_comm]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) c.log2)
    rw [← Nat.pow_mul, Nat.mul_comm 3 c.log2, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  rw [show 18*c^3 = (6*c^3)*3 by omega, ← Nat.div_div_eq_div_mul]
  apply Nat.le_trans _ ((explicit_cover hu hv h5 hc).density hT N)
  exact Nat.div_le_div_right (Nat.le_trans
    (Nat.div_le_div_left hsc (Nat.pow_pos (by decide))) (Nat.le_succ _))

/-- Sparsity along a suitable progression is enough to produce deep
grids. The step may depend on the desired density. -/
theorem deep_of_sparse
    (hs : ∀ B, 0 < B → ∃ T N, 0 < T ∧ tally u v T N < N / B) :
    Deep u v := by
  apply Classical.byContradiction
  intro h
  obtain ⟨k, hk⟩ := covered_iff.mpr h
  obtain ⟨T, N, hT, ht⟩ := hs (6^k*3) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
  rw [← Nat.div_div_eq_div_mul] at ht
  exact Nat.not_lt_of_ge
    (Nat.le_trans (Nat.div_le_div_right (Nat.le_succ _)) (hk.density hT N)) ht

/-- The zero / nonzero sequence restricted to `T,2T,...` is eventually
periodic, with a positive period. -/
def PeriodicOutcomes (u v T : Nat) : Prop :=
  ∃ p N, 0 < p ∧ ∀ n ≥ N,
    (value u v (T*(n+p)) = 0 ↔ value u v (T*n) = 0)

/-- In each sufficiently large period multiple the outcomes agree at
`m` and `2m`. A zero there would contradict the legal division by two. -/
theorem PeriodicOutcomes.misses (h : PeriodicOutcomes u v T) (hT : 0 < T) :
    ∃ X, 0 < X ∧ ∀ r, 0 < r → value u v (X*r) ≠ 0 := by
  obtain ⟨p, N, hp, per⟩ := h
  have iter (m : Nat) (hm : N ≤ m) (a : Nat) :
      value u v (T*(m+p*a)) = 0 ↔ value u v (T*m) = 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega)]
      exact ih
  have hbase := Nat.mul_pos hp (Nat.succ_pos N)
  refine ⟨T*(p*(N+1)), Nat.mul_pos hT hbase, ?_⟩
  intro r hr hz
  let m := p*(N+1)*r
  have hm : N ≤ m := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_mul_of_pos_right _ hr))
  have hm' : 0 < m := Nat.mul_pos hbase hr
  rw [Nat.mul_assoc] at hz
  have h₂ := (iter m hm ((N+1)*r)).mpr hz
  rw [← Nat.mul_assoc p (N+1) r, show p*(N+1)*r = m from rfl,
    ← Nat.two_mul, Nat.mul_left_comm T 2] at h₂
  exact Tracks.quotient_ne (Or.inl rfl) (Nat.mul_pos hT hm') h₂ hz

/-- A periodic outcome subsequence on any positive step implies deep
grids. The result concerns outcomes, not equality of the full values. -/
theorem deep_of_periodic (h : PeriodicOutcomes u v T) (hT : 0 < T) : Deep u v := by
  obtain ⟨X, hX, hm⟩ := h.misses hT
  apply Classical.byContradiction
  intro hd
  obtain ⟨k, hk⟩ := covered_iff.mpr hd
  obtain ⟨i, _, j, _, hz⟩ := hk X hX
  exact hm _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hz

/-- Under uniform convergence, every sequence of outcomes along positive
multiples is aperiodic, even after discarding an arbitrary prefix. -/
theorem no_periodic_multiples (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hc : PaperBound u v c) (hT : 0 < T) : ¬ PeriodicOutcomes u v T :=
  fun h => Grid.no_bound hu hv hp (deep_of_periodic h hT) ⟨c, hc⟩

end IMark.Long.MultipleDensity
