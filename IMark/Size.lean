import IMark.Fast

/-!
# A polynomial bound on the number of stored heaps

On a query path the product of divisors can be written with one
exponent per divisor. For a fixed product p, every query lies in
the interval [floor(N/p) - c, floor(N/p)]. These intervals are
used for the proof only. The evaluator never enumerates them.
-/

namespace IMark.Fast

variable {d t p s q n N c x : Nat} {D : List Nat} {C : Cache}

/-- All products obtained by using each listed divisor at most t
times. Possible repetitions make this an upper-counting device. -/
def products : List Nat → Nat → List Nat
  | [], _ => [1]
  | d :: ds, t => (List.range (t + 1)).flatMap fun i =>
      (products ds t).map fun p => d ^ i * p

private theorem mem_products {ds : List Nat} :
    p ∈ products (d :: ds) t ↔
      ∃ i ≤ t, ∃ r ∈ products ds t, d ^ i * r = p := by
  simp [products, Nat.lt_succ_iff]

private theorem product_one (D : List Nat) (t : Nat) : 1 ∈ products D t := by
  induction D with
  | nil => simp [products]
  | cons d ds ih => exact mem_products.mpr ⟨0, by omega, 1, ih, by simp⟩

private theorem enlarge {u : Nat} (h : p ∈ products D t) (htu : t ≤ u) :
    p ∈ products D u := by
  induction D generalizing p with
  | nil => simpa [products] using h
  | cons d ds ih =>
    obtain ⟨i, hi, r, hr, rfl⟩ := mem_products.mp h
    exact mem_products.mpr ⟨i, by omega, r, ih hr, rfl⟩

private theorem extend (h : p ∈ products D t) (hd : d ∈ D) :
    p * d ∈ products D (t + 1) := by
  induction D generalizing p with
  | nil => simp at hd
  | cons e ds ih =>
    obtain ⟨i, hi, r, hr, rfl⟩ := mem_products.mp h
    rcases List.mem_cons.mp hd with rfl | he
    · refine mem_products.mpr ⟨i + 1, by omega, r, enlarge hr (by omega), ?_⟩
      rw [Nat.pow_succ]
      ac_rfl
    · exact mem_products.mpr ⟨i, by omega, r * d, ih hr he, (Nat.mul_assoc ..).symm⟩

private theorem flatten_length {α β : Type} (xs : List α) (f : α → List β)
    (b : Nat) (h : ∀ i, (f i).length = b) : (xs.flatMap f).length = xs.length * b := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [h, ih, Nat.succ_mul, Nat.add_comm]

theorem products_length (D : List Nat) (t : Nat) :
    (products D t).length = (t + 1) ^ D.length := by
  induction D with
  | nil => simp [products]
  | cons d ds ih =>
    rw [products, flatten_length _ _ ((t + 1) ^ ds.length) (by intro i; simp [ih])]
    simp [Nat.pow_succ, Nat.mul_comm]

/-- A child of a heap in the p-interval stays in the p*d-interval.
The error never exceeds c because each division shrinks it by at
least a factor of two. -/
private theorem child (hlo : n ≤ N / p) (hhi : N / p ≤ n + c)
    (hcn : c < n) (hq : q ∈ queries D (n - c) c) :
    ∃ d ∈ D, q ≤ N / (p * d) ∧ N / (p * d) ≤ q + c := by
  obtain ⟨m, hm, hm', hmoves⟩ := mem_queries.mp hq
  obtain ⟨d, hd, hbig, _, hdiv, rfl⟩ := mem_divisions.mp hmoves
  refine ⟨d, hd, ?_⟩
  rw [← Nat.div_div_eq_div_mul]
  have hp : 0 < d := by omega
  have hmul := Nat.mul_div_cancel' hdiv
  have hcc := Nat.mul_le_mul_right c (show 2 ≤ d by omega)
  constructor
  · exact Nat.div_le_div_right (by omega)
  · rw [Nat.div_le_iff_le_mul_add_pred hp, Nat.mul_add]
    omega

private theorem new_in_fold (visit : Nat → Cache → Cache) {xs : List Nat}
    (h : x ∈ xs.foldl (fun acc i => visit i acc) C) (h0 : x ∉ C) :
    ∃ q ∈ xs, ∃ B, x ∈ visit q B ∧ x ∉ B := by
  induction xs generalizing C with
  | nil => exact False.elim (h0 h)
  | cons q qs ih =>
    by_cases hq : x ∈ visit q C
    · exact ⟨q, by simp, C, hq, h0⟩
    obtain ⟨i, hi, B, hb⟩ := ih (C := visit q C) h hq
    exact ⟨i, by simp [hi], B, hb⟩

private theorem location {fuel : Nat} (hp : p ∈ products D t)
    (hlo : n ≤ N / p) (hhi : N / p ≤ n + c)
    (h : x ∈ fill s D c fuel n C) (h0 : x ∉ C) :
    ∃ r ∈ products D (t + fuel), x ≤ N / r ∧ N / r ≤ x + c := by
  induction fuel generalizing n p C t with
  | zero =>
    rw [fill] at h
    have he := beq_iff_eq.mp ((Std.HashMap.mem_insert.mp h).resolve_right h0)
    exact ⟨p, hp, by omega, by omega⟩
  | succ fuel ih =>
    by_cases he : x = n
    · exact ⟨p, enlarge hp (by omega), by omega, by omega⟩
    rw [fill] at h
    split at h
    · exact False.elim (h0 h)
    split at h
    · have := beq_iff_eq.mp ((Std.HashMap.mem_insert.mp h).resolve_right h0)
      omega
    · rename_i hn
      dsimp only at h
      have hf := (Std.HashMap.mem_insert.mp h).resolve_left
        (show ¬ (n == x) = true from fun h => he (beq_iff_eq.mp h).symm)
      obtain ⟨q, hq, B, hb, hb0⟩ := new_in_fold (fill s D c fuel) hf h0
      obtain ⟨d, hd, hl, hu⟩ := child hlo hhi (by omega) hq
      rw [show t + (fuel + 1) = t + 1 + fuel by omega]
      exact ih (extend hp hd) hl hu hb hb0

/-- A finite superset of all possible memo keys. -/
def envelope (D : List Nat) (c N : Nat) : List Nat :=
  (products D (N.log2 + 1)).flatMap fun p =>
    (List.range (c + 1)).map fun j => N / p - j

theorem keys_subset (s : Nat) (D : List Nat) (c N : Nat) :
    (cache s D c N).keys ⊆ envelope D c N := by
  intro i hi
  have h := Std.HashMap.mem_keys.mp hi
  unfold cache at h
  obtain ⟨p, hp, hl, hu⟩ := location (product_one D 0)
    (N := N) (by simp) (by simp) h (by simp)
  apply List.mem_flatMap.mpr
  exact ⟨p, by simpa using hp, List.mem_map.mpr
    ⟨N / p - i, List.mem_range.mpr (by omega), by omega⟩⟩

/-- For fixed D and c, the number of distinct stored heap sizes is
polynomial in the bit length of the input. This counts keys, not CPU
instructions or bytes. -/
theorem cache_size (s : Nat) (D : List Nat) (c N : Nat) :
    (cache s D c N).size ≤ (N.log2 + 2) ^ D.length * (c + 1) := by
  have h := Std.HashMap.nodup_keys.length_le_of_subset (keys_subset s D c N)
  rw [Std.HashMap.length_keys, envelope,
    flatten_length _ _ (c + 1) (by intro p; simp), products_length] at h
  exact h

end IMark.Fast
