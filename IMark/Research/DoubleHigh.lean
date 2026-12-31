import IMark.Research.DoubleLow

/-!
# An adjacent pair of low values

On the aligned row, positions 7, 11 and 13 cannot divide. If there were
no adjacent low values, each would have to be low. At positions 10 and
14 the two required low inputs could only be the immediately preceding
heap and the exact half. This forces the two halves to have equal values,
although they differ by the legal subtraction `2*k`.
-/

namespace IMark.Long.Double

variable {k m s a j t : Nat} {p q B : Nat → Bool}

private theorem step_two_ne (hk : 0 < k) (m : Nat) :
    value k (2*k) m ≠ value k (2*k) (m+2*k) := by
  rw [real_follows hk (by omega : k < 2*k) 0 (m+2*k) (by omega), Nat.add_sub_cancel]
  intro he
  exact mex_not_mem _ (List.mem_cons.mpr (Or.inl he.symm))

private theorem needs_low (hk : 0 < k) (hm : 2*k ≤ m) (hh : 2 ≤ value k (2*k) m)
    (j : Nat) (hj : j < 2) :
    j = value k (2*k) (m-2*k) ∨ j = value k (2*k) (m-k) ∨ j ∈ divValues k (2*k) m := by
  rw [real_follows hk (by omega : k < 2*k) 0 m (by omega)] at hh
  exact (by simpa only [List.mem_cons] using mem_of_lt_mex (Nat.lt_of_lt_of_le hj hh))

private theorem only_half (hk : 0 < k) (hm : 2*k ≤ m) (he : 2 ∣ m) (ht : ¬ 3 ∣ m)
    (hh : 2 ≤ value k (2*k) m) (hh' : 2 ≤ value k (2*k) (m-2*k)) :
    value k (2*k) (m-k) + value k (2*k) (m/2) = 1 := by
  have h₀ := needs_low hk hm hh 0 (by decide)
  have h₁ := needs_low hk hm hh 1 (by decide)
  simp [divValues, divisions, he, ht, show 0 < m by omega] at h₀ h₁
  omega

theorem Aligned.adjacent (h : Aligned k s) :
    ∃ i, i < 14 ∧ value k (2*k) (s+k*i) < 2 ∧ value k (2*k) (s+k*(i+1)) < 2 := by
  apply Classical.byContradiction
  intro hn
  let G := value k (2*k)
  have hb := h.big
  have hk := h.positive
  have sep (i : Nat) (hi : i < 14) :
      2 ≤ G (s+k*i) ∨ 2 ≤ G (s+k*i+k) := by
    by_cases he : G (s+k*i) < 2
    · right
      apply Nat.le_of_not_lt
      intro hx
      exact hn ⟨i, hi, he, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact hx⟩
    exact Or.inl (by omega)
  have low (i : Nat) (hi : i < 14) (hl : 2 ≤ i) (he : ¬ 2 ∣ i) (ht : ¬ 3 ∣ i) :
      G (s+k*i) < 2 := by
    by_cases hz : 2 ≤ G (s+k*i)
    · have h₂ : ¬ 2 ∣ s+k*i := fun hw => he ((h.dvd (by decide : 2 ∣ 36) i).mp hw)
      have h₃ : ¬ 3 ∣ s+k*i := fun hw => ht ((h.dvd (by decide : 3 ∣ 36) i).mp hw)
      have h₀ := needs_low hk (by omega) hz 0 (by decide)
      have h₁ := needs_low hk (by omega) hz 1 (by decide)
      simp [divValues, divisions, h₂, h₃] at h₀ h₁
      have hh := sep (i-2) (by omega)
      have hmul := Nat.mul_le_mul_left k hl
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm k 2,
        show s+(k*i-2*k) = s+k*i-2*k by omega,
        show s+k*i-2*k+k = s+k*i-k by omega] at hh
      unfold G at hh
      omega
    omega
  have low₇ := low 7 (by decide) (by decide) (by decide) (by decide)
  have low₁₁ := low 11 (by decide) (by decide) (by decide) (by decide)
  have low₁₃ := low 13 (by decide) (by decide) (by decide) (by decide)
  have high₈ := (sep 7 (by decide)).resolve_left (Nat.not_le_of_lt low₇)
  have high₁₀ := (sep 10 (by decide)).resolve_right (by
    rw [show s+k*10+k = s+k*11 by omega]; exact Nat.not_le_of_lt low₁₁)
  have high₁₂ := (sep 11 (by decide)).resolve_left (Nat.not_le_of_lt low₁₁)
  have high₁₄ := (sep 13 (by decide)).resolve_left (Nat.not_le_of_lt low₁₃)
  rw [show s+k*7+k = s+k*10-2*k by omega] at high₈
  rw [show s+k*11+k = s+k*14-2*k by omega] at high₁₂
  rw [show s+k*13+k = s+k*14 by omega] at high₁₄
  have he₁₀ := only_half hk (by omega)
    ((h.dvd (by decide : 2 ∣ 36) 10).mpr (by decide))
    (fun hh => (by decide : ¬ 3 ∣ 10) ((h.dvd (by decide : 3 ∣ 36) 10).mp hh)) high₁₀ high₈
  have he₁₄ := only_half hk (by omega)
    ((h.dvd (by decide : 2 ∣ 36) 14).mpr (by decide))
    (fun hh => (by decide : ¬ 3 ∣ 14) ((h.dvd (by decide : 3 ∣ 36) 14).mp hh)) high₁₄ high₁₂
  have hne := step_two_ne hk (s+k*9)
  have hne' := step_two_ne hk (s+k*11)
  have hq := step_two_ne hk ((s+k*10)/2)
  rw [show s+k*9+2*k = s+k*11 by omega] at hne
  rw [show s+k*11+2*k = s+k*13 by omega] at hne'
  rw [show (s+k*10)/2+2*k = (s+k*14)/2 by omega] at hq
  rw [show s+k*10-k = s+k*9 by omega] at he₁₀
  rw [show s+k*14-k = s+k*13 by omega] at he₁₄
  unfold G at low₁₁ low₁₃
  omega

theorem advance (ha : a+2*k ≤ s) (hp : Rank.Tracks k (2*k) a B p)
    (hq : Rank.Tracks k (2*k) a B q) (he : main k s p j = main k s q j) (ht : j ≤ t) :
    main k s p t = main k s q t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero => exact he
  | succ i ih =>
    change main k s p (j+i+1) = main k s q (j+i+1)
    unfold main at ih ⊢
    rw [Nat.mul_succ, ← Nat.add_assoc, age_add, age_add,
      track_hit hp (by omega), track_hit hq (by omega), ih]

theorem Aligned.high (h : Aligned k s) (ha : a+2*k ≤ s) (hj : 2 ≤ j)
    (hp : Rank.Tracks k (2*k) a (Rank.block k (2*k) j) p)
    (hq : Rank.Tracks k (2*k) a (Rank.block k (2*k) j) q) :
    main k s p 77 = main k s q 77 := by
  obtain ⟨i, hi, h₁, h₂⟩ := h.adjacent
  have hf (r : Nat → Bool) (hr : Rank.Tracks k (2*k) a (Rank.block k (2*k) j) r) :
      main k s r (i+2) = 2 := by
    have h₁' : r (s+k*i) = false := by
      rw [hr _ (by omega)]
      simp [Rank.block, show value k (2*k) (s+k*i) < j by omega]
    have h₂' : r (s+k*(i+1)) = false := by
      rw [hr _ (by omega)]
      simp [Rank.block, show value k (2*k) (s+k*(i+1)) < j by omega]
    rw [main, age, show s+k*(i+2)-k = s+k*(i+1) by rw [Nat.mul_add, Nat.mul_succ k i]; omega,
      show s+k*(i+2)-2*k = s+k*i by rw [Nat.mul_add]; omega, h₁', h₂']
    rfl
  exact advance ha hp hq ((hf p hp).trans (hf q hq).symm) (by omega)

end IMark.Long.Double
