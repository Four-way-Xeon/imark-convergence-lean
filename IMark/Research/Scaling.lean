import IMark.Research.Nine

/-!
# Scaling both subtractions by a factor coprime to six

Exact division by 2 or 3 preserves the multiples of such a factor.
A legal seed can therefore be embedded into a longer seed, padding the
unused residues with zeros. Positive starting points allow a shift of
up to `k-1` positions to the left, which preserves sharp lower bounds
under multiplication by `k`.
-/

namespace IMark.Long.Scaling

variable {k u v a b m n c C : Nat} {f g : Nat → Nat}

private theorem unit_info (hk : Nat.gcd k 6 = 1) :
    0 < k ∧ k%2 = 1 ∧ (k%3 = 1 ∨ k%3 = 2) := by
  have h₂ : ¬ 2 ∣ k := by
    intro h
    have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
    rw [hk] at this
    omega
  have h₃ : ¬ 3 ∣ k := by
    intro h
    have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
    rw [hk] at this
    omega
  omega

private theorem div_scale (hk : Nat.gcd k 6 = 1) (m : Nat) :
    divisions [2,3] (k*m) = (divisions [2,3] m).map (fun q => k*q) := by
  obtain ⟨hpos, h₂, h₃⟩ := unit_info hk
  have he : 2 ∣ k*m ↔ 2 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, h₂]
    omega
  have ht : 3 ∣ k*m ↔ 3 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
    rcases h₃ with h | h <;> rw [h] <;> omega
  by_cases hm : 0 < m
  · by_cases h : 2 ∣ m <;> by_cases h' : 3 ∣ m <;>
      simp [divisions, Nat.mul_pos_iff_of_pos_left hpos, hm, he, ht, h, h'] <;>
      simp_all [Nat.mul_div_assoc]
  have : m = 0 := by omega
  simp [this, divisions]

theorem moves_scale (hk : Nat.gcd k 6 = 1) (u v m : Nat) :
    moves (k*u) (k*v) (k*m) = (moves u v m).map (fun q => k*q) := by
  have hpos := (unit_info hk).1
  simp only [moves, IMark.moves, Nat.mul_pos_iff_of_pos_left hpos,
    Nat.mul_le_mul_left_iff hpos, div_scale hk]
  split <;> split <;> simp [Nat.mul_sub_left_distrib]

theorem value_scale (hk : Nat.gcd k 6 = 1) (u v m : Nat) :
    value (k*u) (k*v) (k*m) = value u v m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [value_eq, value_eq u v m, moves_scale hk, List.map_map]
    apply congrArg mex
    apply List.map_congr_left
    intro q hq
    exact ih q (smaller hq)

theorem divValues_scale (hk : Nat.gcd k 6 = 1) (u v m : Nat) :
    divValues (k*u) (k*v) (k*m) = divValues u v m := by
  rw [divValues, divValues, div_scale hk, List.map_map]
  apply List.map_congr_left
  intro q _
  exact value_scale hk u v q

private def extend (k u v b : Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  if 0 < k*u ∧ k*u < k*v ∧ b+k*v ≤ m then
    mex (extend k u v b f (m-k*v) :: extend k u v b f (m-k*u) :: divValues (k*u) (k*v) m)
  else if k ∣ m then f (m/k) else 0
termination_by m

private theorem extend_legal (hk : Nat.gcd k 6 = 1) (hu : 0 < u) (hv : u < v)
    (hl : b ≤ k*a) (hr : k*a < b+k) (hf : Legal u v a f) :
    Legal (k*u) (k*v) b (extend k u v b f) := by
  have hp := (unit_info hk).1
  constructor
  · intro m hm
    rw [extend, ite_eq_left ⟨Nat.mul_pos hp hu, Nat.mul_lt_mul_of_pos_left hv hp, hm⟩]
  intro m hlo hhi
  rw [extend, ite_eq_right (by omega)]
  split
  · rename_i hd
    obtain ⟨n, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left n hp, moves_scale hk, List.length_map]
    apply hf.2 n
    · have : k*a < k*(n+1) := by rw [Nat.mul_succ]; omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hp).mp this)
    · apply (Nat.mul_lt_mul_left hp).mp
      rw [Nat.mul_add]
      omega
  exact Nat.zero_le _

private theorem extend_at (hk : Nat.gcd k 6 = 1) (hu : 0 < u) (hv : u < v)
    (hl : b ≤ k*a) (hr : k*a < b+k) (hf : Legal u v a f) (hm : a ≤ m) :
    extend k u v b f (k*m) = f m := by
  have hp := (unit_info hk).1
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < a+v
    · have ht := Nat.mul_le_mul_left k h
      change k*(m+1) ≤ k*(a+v) at ht
      rw [Nat.mul_succ, Nat.mul_add] at ht
      rw [extend, ite_eq_right (by omega), ite_eq_left (show k ∣ k*m from ⟨m, rfl⟩),
        Nat.mul_div_cancel_left m hp]
    have ht := Nat.mul_le_mul_left k (show a+v ≤ m by omega)
    rw [Nat.mul_add] at ht
    rw [(extend_legal hk hu hv hl hr hf).1 _ (by omega), hf.1 m (by omega),
      ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib,
      ih (m-v) (by omega) (by omega), ih (m-u) (by omega) (by omega),
      divValues_scale hk]

/-- A scaled bound descends to any `c` for which `k*c` reaches it. -/
theorem descend (hk : Nat.gcd k 6 = 1) (hu : 0 < u) (hv : u < v)
    (hc : PaperBound (k*u) (k*v) C) (hle : C ≤ k*c) : PaperBound u v c := by
  have hp := (unit_info hk).1
  refine ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans hc.1 hle) hp, ?_⟩
  intro a f g hf hg m hm _
  have hl := Nat.le_refl (k*a)
  have hr : k*a < k*a+k := by omega
  have ht := Nat.mul_le_mul_left k hm
  rw [Nat.mul_add] at ht
  have he := hc.tail (Nat.mul_pos hp hu) (Nat.mul_lt_mul_of_pos_left hv hp)
    (extend_legal hk hu hv hl hr hf) (extend_legal hk hu hv hl hr hg)
    (m := k*m) (by omega)
  rwa [extend_at hk hu hv hl hr hf (by omega), extend_at hk hu hv hl hr hg (by omega)] at he

theorem descend_ceil (hk : Nat.gcd k 6 = 1) (hu : 0 < u) (hv : u < v)
    (hc : PaperBound (k*u) (k*v) C) : PaperBound u v ((C+k-1)/k) := by
  have hp := (unit_info hk).1
  apply descend hk hu hv hc
  have := Nat.div_add_mod (C+k-1) k
  have := Nat.mod_lt (C+k-1) hp
  omega

/-- Starting the longer seed at `k*(a-1)+1` gains the last `k-1` places,
so a positive-start witness multiplies its lower bound exactly. -/
theorem lift_witness (hk : Nat.gcd k 6 = 1) (hu : 0 < u) (hv : u < v)
    (ha : 0 < a) (hm : a ≤ m) (hf : Legal u v a f) (hg : Legal u v a g)
    (hd : f m ≠ g m) (hc : PaperBound (k*u) (k*v) C) :
    k*(m+1-a) ≤ C := by
  have hp := (unit_info hk).1
  let b := k*a-k+1
  have ht : k ≤ k*a := by simpa using Nat.mul_le_mul_left k ha
  have hl : b ≤ k*a := by unfold b; omega
  have hr : k*a < b+k := by unfold b; omega
  by_cases he : b+C ≤ k*m
  · have heq := hc.tail (Nat.mul_pos hp hu) (Nat.mul_lt_mul_of_pos_left hv hp)
      (extend_legal hk hu hv hl hr hf) (extend_legal hk hu hv hl hr hg) he
    rw [extend_at hk hu hv hl hr hf hm, extend_at hk hu hv hl hr hg hm] at heq
    exact False.elim (hd heq)
  rw [Nat.mul_sub_left_distrib, Nat.mul_succ]
  unfold b at he
  omega

theorem no_bound (hk : Nat.gcd k 6 = 1) (hu : 0 < u) (hv : u < v)
    (hn : ∀ c, ¬ PaperBound u v c) (C : Nat) : ¬ PaperBound (k*u) (k*v) C :=
  fun hc => hn _ (descend_ceil hk hu hv hc)

theorem no_bound_nine (hk : Nat.gcd k 6 = 1) (hu : 0 < u) (hv : u < v)
    (hs : u+v = 9) (C : Nat) : ¬ PaperBound (k*u) (k*v) C :=
  no_bound hk hu hv (Nine.no_bound hu hv hs) C

end IMark.Long.Scaling
