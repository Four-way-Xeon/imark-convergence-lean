import IMark.Research.Complexity

/-!
# Unconditional factor complexity for two subtractions and two divisions

Even when no synchronization result is known, we can still bound the
factor complexity. At each internal node store the `v` values immediately
before the block. These allow reconstruction by the game rule alone.
There are `k(k+1)/2` internal nodes up to division depth `k`, giving a
quasipolynomial bound and zero entropy for the true sequence.
-/

namespace IMark.Long.Complexity

variable {u v x y r i j k t w L : Nat}

/-- A length-`2*w` block follows from its two quotient blocks, its left
boundary and the residues of its right endpoint. -/
private theorem lift_boundary (hu : 0 < u) (hv : u < v)
    (hx : 2*v + 2*w ≤ x) (hy : 2*v + 2*w ≤ y)
    (h₂ : x % 2 = y % 2) (h₃ : x % 3 = y % 3)
    (e₂ : Agree u v (x/2) (y/2) w) (e₃ : Agree u v (x/3) (y/3) w)
    (edge : Agree u v (x-2*w) (y-2*w) v) :
    Agree u v x y (2*w) := by
  have recovers : ∀ r < 2*w+v, value u v (x-r) = value u v (y-r) := by
    intro r hr
    generalize hn : 2*w+v-r = n
    induction n using Nat.strongRecOn generalizing r with
    | ind n ih =>
      by_cases he : 2*w ≤ r
      · have hb := edge (r-2*w) (by omega)
        rw [Nat.sub_sub, Nat.sub_sub, Nat.add_sub_of_le he] at hb
        exact hb
      · rw [real_follows hu hv 0 (x-r) (by omega), real_follows hu hv 0 (y-r) (by omega),
          same_divisions h₂ h₃ e₂ e₃ (by omega) (by omega) (by omega)]
        simp only [Nat.sub_sub]
        rw [ih (n-v) (by omega) (r+v) (by omega) (by omega),
          ih (n-u) (by omega) (r+u) (by omega) (by omega)]
  exact fun r h => recovers r (by omega)

/-- At level `i+j < k` the requested block has length `2^(k-(i+j))`.
Record the `v` true values just before it. -/
def Borders (u v k x y : Nat) : Prop :=
  ∀ i j, i+j < k →
    Agree u v (x / (2^i * 3^j) - 2^(k-(i+j))) (y / (2^i * 3^j) - 2^(k-(i+j))) v

private theorem Borders.two (h : Borders u v (k+1) x y) :
    Borders u v k (x/2) (y/2) := by
  intro i j hij
  have e := h (i+1) j (by omega)
  rw [show k+1-(i+1+j) = k-(i+j) by omega] at e
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show 2 * (2^i * 3^j) = 2^(i+1) * 3^j by rw [Nat.pow_succ]; ac_rfl]
  exact e

private theorem Borders.three (h : Borders u v (k+1) x y) :
    Borders u v k (x/3) (y/3) := by
  intro i j hij
  have e := h i (j+1) (by omega)
  rw [show k+1-(i+(j+1)) = k-(i+j) by omega] at e
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show 3 * (2^i * 3^j) = 2^i * 3^(j+1) by rw [Nat.pow_succ]; ac_rfl]
  exact e

/-- Unlike `reconstruct`, this theorem has no convergence hypothesis.
Here `Leaves u v v ...` asks for just one true value per leaf. -/
theorem reconstruct_with_borders (hu : 0 < u) (hv : u < v)
    (hx : cutoff v k ≤ x) (hy : cutoff v k ≤ y)
    (hp : x % 6^k = y % 6^k) (hl : Leaves u v v k x y) (hb : Borders u v k x y) :
    Agree u v x y (2^k) := by
  induction k generalizing x y with
  | zero => simpa using hl 0 0 rfl
  | succ k ih =>
    obtain ⟨h₂, p₂⟩ := reduce_phase (by decide : 2 ∣ 6) hp
    obtain ⟨h₃, p₃⟩ := reduce_phase (by decide : 3 ∣ 6) hp
    have h := cutoff_large v (k+1)
    have edge : Agree u v (x-2^(k+1)) (y-2^(k+1)) v := by
      simpa using hb 0 0 (by omega)
    rw [cutoff_succ] at hx hy h
    rw [Nat.pow_succ, Nat.mul_comm (2^k)] at h edge ⊢
    exact lift_boundary hu hv (by omega) (by omega) h₂ h₃
      (ih (by omega) (by omega) p₂ hl.two hb.two)
      (ih (by omega) (by omega) p₃ hl.three hb.three) edge

/-! ## Counting boundary data -/

/-- The number of pairs `(i,j)` with `i+j < k`. -/
def triangle (k : Nat) : Nat := k*(k+1)/2

private theorem triangle_succ (k : Nat) : triangle (k+1) = k+1 + triangle k := by
  unfold triangle
  rw [Nat.succ_mul, Nat.mul_succ k (k+1)]
  omega

private def border (u v k x d i : Nat) : Nat :=
  pack 5 (fun r => value u v (x / (2^i * 3^(d-i)) - 2^(k-d) - r)) v

private theorem border_lt (u v k x d i : Nat) : border u v k x d i < 5^v :=
  pack_lt (fun _ => digit_lt _ _ _) _

private def level (u v k x d : Nat) : Nat :=
  pack (5^v) (border u v k x d) (d+1)

private theorem level_lt (u v k x d : Nat) : level u v k x d < (5^v)^(d+1) :=
  pack_lt (border_lt u v k x d) _

private def tower (u v k x : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => level u v k x d + (5^v)^(d+1) * tower u v k x d

private theorem tower_lt (u v k x d : Nat) : tower u v k x d < (5^v)^triangle d := by
  induction d with
  | zero => simp [tower, triangle]
  | succ d ih =>
    rw [tower, triangle_succ, Nat.pow_add _ (d+1) (triangle d)]
    exact pair_lt (level_lt u v k x d) ih

private theorem tower_levels (h : tower u v k x t = tower u v k y t) :
    ∀ d < t, level u v k x d = level u v k y d := by
  induction t with
  | zero => intro d hd; omega
  | succ t ih =>
    rw [tower, tower] at h
    obtain ⟨eq, ht⟩ := pair_unique (level_lt u v k x t) (level_lt u v k y t) h
    intro d hd
    by_cases e : d = t
    · exact e ▸ eq
    · exact ih ht d (by omega)

private theorem tower_borders (h : tower u v k x k = tower u v k y k) :
    Borders u v k x y := by
  intro i j hij
  have he := tower_levels h (i+j) hij
  have e := unpack (border_lt u v k x (i+j)) (border_lt u v k y (i+j)) he i (by omega)
  unfold border at e
  rw [show i+j-i = j by omega] at e
  exact unpack (fun _ => digit_lt _ _ _) (fun _ => digit_lt _ _ _) e

private def tips (u v k x : Nat) : Nat :=
  pack 5 (fun i => value u v (x / (2^i * 3^(k-i)))) (k+1)

private theorem tips_lt (u v k x : Nat) : tips u v k x < 5^(k+1) :=
  pack_lt (fun _ => digit_lt _ _ _) _

private theorem tips_leaves (h : tips u v k x = tips u v k y) : Leaves u v v k x y := by
  intro i j hij r hr
  have hr0 : r = 0 := by omega
  have e := unpack (fun _ => digit_lt _ _ _) (fun _ => digit_lt _ _ _) h i (by omega)
  simpa [hr0, show k-i = j by omega] using e

/-- Raw code with the phase, leaf values and all internal boundaries. -/
def rawCode (u v k x : Nat) : Nat :=
  phase v k x + ((2*v+2)*6^k) * (tips u v k x + 5^(k+1)*tower u v k x k)

/-- Capacity of the raw code, independent of any convergence bound. -/
def rawVolume (v k : Nat) : Nat :=
  (2*v+2)*6^k * (5^(k+1) * (5^v)^triangle k)

theorem rawCode_lt (u v k x : Nat) : rawCode u v k x < rawVolume v k :=
  pair_lt (phase_lt v k x) (pair_lt (tips_lt u v k x) (tower_lt u v k x k))

theorem rawCode_determines (hu : 0 < u) (hv : u < v)
    (he : rawCode u v k x = rawCode u v k y) : Agree u v x y (2^k) := by
  obtain ⟨hp, h⟩ := pair_unique (phase_lt v k x) (phase_lt v k y) he
  obtain ⟨ht, hb⟩ := pair_unique (tips_lt u v k x) (tips_lt u v k y) h
  unfold phase at hp
  split at hp <;> split at hp
  · rw [hp]
    exact fun _ _ => rfl
  · omega
  · omega
  · exact reconstruct_with_borders hu hv (by omega) (by omega) (by omega)
      (tips_leaves ht) (tower_borders hb)

/-- The unconditional estimate for all `L ≤ 2^k`. -/
theorem count_le_rawVolume (hu : 0 < u) (hv : u < v) (hL : L ≤ 2^k) :
    factorCount u v L ≤ rawVolume v k := by
  apply count_by_codes (fun a => rawCode u v k (a+L-1)) (fun _ => rawCode_lt _ _ _ _)
  intro a b he
  apply blockId_eq_iff.mpr
  intro i hi
  have h := rawCode_determines hu hv he (L-1-i) (by omega)
  rwa [show a+L-1-(L-1-i) = a+i by omega,
    show b+L-1-(L-1-i) = b+i by omega] at h

/-! ## Quasipolynomial growth and zero entropy -/

private theorem exponent_bound (v k : Nat) :
    (2*v+2) + 3*k + (3*(k+1) + 3*v*triangle k) ≤ (5*v+8)*(k+1)^2 := by
  have h₁ : k+1 ≤ (k+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : triangle k ≤ (k+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.div_le_self _ _)
      (Nat.mul_le_mul_right _ (Nat.le_succ k))
  have h₃ := Nat.le_mul_of_pos_right v (show 0 < (k+1)^2 by omega)
  have h₄ := Nat.mul_le_mul_left v h₂
  rw [Nat.add_mul, Nat.mul_assoc 5 v, Nat.mul_assoc 3 v]
  omega

private theorem rawVolume_bound (v k : Nat) : rawVolume v k ≤ 2^((5*v+8)*(k+1)^2) := by
  have h : 2*v+2 ≤ 2^(2*v+2) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  calc
    rawVolume v k ≤
        (2^(2*v+2) * (2^3)^k) * ((2^3)^(k+1) * ((2^3)^v)^triangle k) :=
      Nat.mul_le_mul (Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _))
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _))
    _ = 2^((2*v+2) + 3*k + (3*(k+1) + 3*v*triangle k)) := by
      simp only [Nat.pow_add, Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (exponent_bound v k)

/-- The uniform estimate `p(L) ≤ 2^((5v+8)(⌊log₂ L⌋+2)²)`. No convergence,
periodicity or regularity hypothesis is imposed on the true sequence. -/
theorem quasipolynomial (hu : 0 < u) (hv : u < v) (L : Nat) :
    factorCount u v L ≤ 2^((5*v+8)*(L.log2+2)^2) :=
  Nat.le_trans (count_le_rawVolume hu hv (Nat.le_of_lt Nat.lt_log2_self))
    (rawVolume_bound _ _)

/-- A convenient elementary comparison for the final entropy estimate. -/
private theorem square_small {m : Nat} (hm : 10 ≤ m) : (2*m+3)^2 ≤ 2^m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction n with
  | zero => decide
  | succ n ih =>
    rw [← Nat.add_assoc 10 n 1, Nat.pow_succ 2 (10+n)]
    have double (z : Nat) (hz : 5 ≤ z) : (z+2)^2 ≤ z^2*2 := by
      have h := Nat.mul_le_mul_right z hz
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add]
      omega
    rw [show 2*(10+n+1)+3 = (2*(10+n)+3)+2 by omega]
    exact Nat.le_trans (double _ (by omega)) (Nat.mul_le_mul_right 2 ih)

/-- Zero entropy in an integer formulation. For every fixed positive
`t`, eventually `p(L)^t ≤ 2^L`. This gives an explicit threshold and
also allows `t = 0`. -/
theorem entropy_bound (hu : 0 < u) (hv : u < v) (t : Nat)
    (hL : 2^(2*((5*v+8)*t+10)) ≤ L) : factorCount u v L ^ t ≤ 2^L := by
  have hpos : L ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hL)
  have hlog := (Nat.le_log2 hpos).mpr hL
  let m := L.log2/2
  have hm : (5*v+8)*t + 10 ≤ m := by unfold m; omega
  have hcost : (5*v+8)*t ≤ 2^m :=
    Nat.le_trans (by omega : (5*v+8)*t ≤ m) (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have hsq : (L.log2+2)^2 ≤ 2^m :=
    Nat.le_trans (Nat.pow_le_pow_left (by unfold m; omega : L.log2+2 ≤ 2*m+3) 2)
      (square_small (by omega))
  apply Nat.le_trans (Nat.pow_le_pow_left (quasipolynomial hu hv L) t)
  rw [← Nat.pow_mul, show (5*v+8)*(L.log2+2)^2*t = (5*v+8)*t*(L.log2+2)^2 by ac_rfl]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans (Nat.mul_le_mul hcost hsq)
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold m; omega : m+m ≤ L.log2))
    (Nat.log2_self_le hpos)

/-- Every true Grundy sequence in this model has zero entropy. -/
theorem zero_entropy (hu : 0 < u) (hv : u < v) :
    ∀ t : Nat, ∃ N : Nat, ∀ L ≥ N, factorCount u v L ^ t ≤ 2^L :=
  fun t => ⟨_, fun _ hL => entropy_bound hu hv t hL⟩

end IMark.Long.Complexity
