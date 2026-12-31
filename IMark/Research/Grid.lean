import IMark.Research.Tracks

/-!
# A multiplicative obstruction to uniform convergence

If every value in a triangular array of exact quotients is nonzero, a
long arithmetic progression ending at the top has no zero division
follower. A zero strictly earlier on that progression would persist
until the top. Each quotient layer therefore more than doubles the
number of available backwards steps.

The conclusion is conditional. We do not assume or prove that arrays
of unbounded depth occur in either starred game.
-/

namespace IMark.Long.Grid

open Tracks

variable {u v n m k t c : Nat}

/-- Nonzero values at the top and all quotients through depth `k`.
The divisibility hypothesis `6^k ∣ n` will ensure all are exact. -/
def Clear (u v n k : Nat) : Prop :=
  ∀ i j, i + j ≤ k → value u v (n / 2^i / 3^j) ≠ 0

theorem Clear.top (h : Clear u v n k) : value u v n ≠ 0 := by
  simpa using h 0 0 (by omega)

theorem Clear.restrict (h : Clear u v n k) (ht : t ≤ k) : Clear u v n t := by
  intro i j hij
  exact h i j (by omega)

theorem Clear.half (h : Clear u v n (k+1)) : Clear u v (n/2) k := by
  intro i j hij
  simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2^i) 2,
    Nat.mul_assoc] using h (i+1) j (by omega)

theorem Clear.third (h : Clear u v n (k+1)) : Clear u v (n/3) k := by
  intro i j hij
  simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 3 (2^i),
    Nat.mul_comm (3^j) 3, Nat.mul_assoc] using h i (j+1) (by omega)

/-- The step size can be cancelled modulo each divisor. -/
def GoodStep (p : Nat) : Prop :=
  (∀ i, 2 ∣ i * p → 2 ∣ i) ∧ (∀ i, 3 ∣ i * p → 3 ∣ i)

theorem good_five : GoodStep 5 := by
  constructor <;> intro i hi <;> omega

/-- Number of backwards steps available from the top. -/
def radius : Nat → Nat
  | 0 => 0
  | k+1 => 2 * (radius k + 1)

theorem radius_eq (k : Nat) : radius k + 2 = 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [radius, Nat.pow_succ _ (k+1), ← ih]
    omega

/-- Every point strictly after the left endpoint has no zero division
follower. A zero at the left endpoint itself would already be enough to
contradict the nonzero value at the top. -/
def Corridor (u v n r : Nat) : Prop :=
  (∀ m t, m + t * (u+v) = n → t < r → 0 ∉ divValues u v m) ∧
  (∀ m t, m + t * (u+v) = n → t ≤ r → value u v m ≠ 0)

private theorem backward (hu : 0 < u) (hv : u < v) (htop : value u v n ≠ 0)
    {r : Nat} (hg : ∀ m t, m + t * (u+v) = n → t < r → 0 ∉ divValues u v m) :
    Corridor u v n r := by
  refine ⟨hg, ?_⟩
  intro m t
  induction t generalizing m with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    rintro rfl _
    exact htop
  | succ t ih =>
    intro he ht hz
    have he' : m + (u+v) + t * (u+v) = n := by
      rw [Nat.succ_mul] at he
      omega
    apply ih _ he' (by omega)
    exact (real_step hu hv hz).2.2.mpr (hg _ _ he' (by omega))

theorem divisibility (hd : 6^(k+1) ∣ n) :
    6 ∣ n ∧ 6^k ∣ n/2 ∧ 6^k ∣ n/3 := by
  obtain ⟨a, ha⟩ := hd
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (6^k) 6] at ha
  exact ⟨⟨6^k * a, ha⟩, ⟨3*a, by rw [Nat.mul_left_comm (6^k) 3]; omega⟩,
    ⟨2*a, by rw [Nat.mul_left_comm (6^k) 2]; omega⟩⟩

theorem corridor (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hd : 6^k ∣ n) (h : Clear u v n k) : Corridor u v n (radius k) := by
  induction k generalizing n with
  | zero =>
    apply backward hu hv h.top
    intro m t _ ht
    exact False.elim (Nat.not_lt_zero t ht)
  | succ k ih =>
    obtain ⟨h6, hd2, hd3⟩ := divisibility hd
    have half := (ih hd2 h.half).2
    have third := (ih hd3 h.third).2
    apply backward hu hv h.top
    intro m t he ht hg
    rw [radius] at ht
    rcases gate_cases hg with ⟨hdm, hz⟩ | ⟨hdm, hz⟩
    · obtain ⟨s, rfl⟩ := hp.1 t (by omega)
      rw [Nat.mul_assoc] at he
      exact half (m/2) s (by omega) (by omega) hz
    · obtain ⟨s, rfl⟩ := hp.2 t (by omega)
      rw [Nat.mul_assoc] at he
      exact third (m/3) s (by omega) (by omega) hz

/-- The top need only be large enough that a seed block ending at the
left endpoint fits. -/
theorem bound (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hc : PaperBound u v c) (hd : 6^k ∣ n) (h : Clear u v n k)
    (hl : radius k * (u+v) + v ≤ n+1) :
    radius k * (u+v) + v ≤ c := by
  let a := n - radius k * (u+v)
  have he : a + radius k * (u+v) = n := by unfold a; omega
  have hg := (corridor hu hv hp hd h).1
  apply track_bound hu hv hc (n := a) (by omega) _ (by rw [he]; exact h.top)
  intro j hj hj'
  refine hg _ (radius k - j) ?_ (by omega)
  rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hj']
  exact he

/-- A finite bound forces a true zero in every sufficiently deep
triangle, once the top is large enough. -/
theorem cover (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hc : PaperBound u v c) (hd : 6^k ∣ n)
    (hl : radius k * (u+v) + v ≤ n+1) (hs : c < radius k * (u+v) + v) :
    ∃ i j, i + j ≤ k ∧ value u v (n / 2^i / 3^j) = 0 := by
  apply Classical.byContradiction
  intro h
  have hclear : Clear u v n k := by
    intro i j hij hz
    exact h ⟨i, j, hij, hz⟩
  exact Nat.not_le.mpr hs (bound hu hv hp hc hd hclear hl)

/-- A uniform conclusion requires only arbitrary depths, without a
separate lower bound on the size of each positive top. -/
def Deep (u v : Nat) : Prop :=
  ∀ k, ∃ n, 0 < n ∧ 6^k ∣ n ∧ Clear u v n k

theorem no_bound (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v)) (h : Deep u v) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c, hc⟩
  let r := radius (c+1) * (u+v) + v
  have hr : c < r := by
    have hrad (j : Nat) : j ≤ radius j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => rw [radius]; omega
    have he := Nat.mul_le_mul_left (radius (c+1)) (show 1 ≤ u+v by omega)
    rw [Nat.mul_one] at he
    have := hrad (c+1)
    unfold r
    omega
  obtain ⟨n, hn, hd, hg⟩ := h r
  have hl : r ≤ n+1 := by
    have hpow (j : Nat) : j+1 ≤ 6^j := by
      induction j with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ]; omega
    have := Nat.le_of_dvd hn hd
    have := hpow r
    omega
  have hd' : 6^(c+1) ∣ n := by
    apply Nat.dvd_trans _ hd
    exact Nat.pow_dvd_pow 6 hr
  exact Nat.not_le.mpr hr (bound hu hv hp hc hd' (hg.restrict hr) hl)

theorem no_bound14 (h : Deep 1 4) : ¬ ∃ c, PaperBound 1 4 c :=
  no_bound (by decide) (by decide) good_five h

theorem no_bound23 (h : Deep 2 3) : ¬ ∃ c, PaperBound 2 3 c :=
  no_bound (by decide) (by decide) good_five h

end IMark.Long.Grid
