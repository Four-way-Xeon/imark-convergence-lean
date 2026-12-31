import IMark.Research.ComplexityMultiples

/-!
# Rectangular quotient grids

Division by 3 contracts a displacement more rapidly than division by 2.
Choose the two depths independently. A corridor of length comparable
to `c` can then be certified with a top multiplier of size `O(c²)`.
The resulting lower density guarantee holds in every finite prefix on
every progression of positive multiples.
-/

namespace IMark.Long.MultipleDensity

open Grid Tracks

variable {u v n m a b i j t r k T c : Nat}

def BoxClear (u v n a b : Nat) : Prop :=
  ∀ i ≤ a, ∀ j ≤ b, value u v (n / 2^i / 3^j) ≠ 0

private theorem BoxClear.top (h : BoxClear u v n a b) : value u v n ≠ 0 := by
  simpa using h 0 (by omega) 0 (by omega)

private theorem BoxClear.half (h : BoxClear u v n (a+1) b) :
    BoxClear u v (n/2) a b := by
  intro i hi j hj
  rw [Nat.div_div_eq_div_mul n 2, show 2*2^i = 2^(i+1) by rw [Nat.pow_succ, Nat.mul_comm]]
  exact h (i+1) (by omega) j hj

private theorem BoxClear.third (h : BoxClear u v n a (b+1)) :
    BoxClear u v (n/3) a b := by
  intro i hi j hj
  rw [Nat.div_div_eq_div_mul n 3, Nat.mul_comm 3 (2^i), ← Nat.div_div_eq_div_mul n (2^i) 3,
    Nat.div_div_eq_div_mul (n/2^i), show 3*3^j = 3^(j+1) by rw [Nat.pow_succ, Nat.mul_comm]]
  exact h i hi (j+1) (by omega)

private theorem factors_two (h : 2^(a+1)*3^b ∣ n) : 2 ∣ n ∧ 2^a*3^b ∣ n/2 := by
  obtain ⟨z, hz⟩ := h
  have e : n = 2*(2^a*3^b*z) := by rw [hz, Nat.pow_succ 2]; ac_rfl
  exact ⟨⟨_, e⟩, ⟨z, by omega⟩⟩

private theorem factors_three (h : 2^a*3^(b+1) ∣ n) : 3 ∣ n ∧ 2^a*3^b ∣ n/3 := by
  obtain ⟨z, hz⟩ := h
  have e : n = 3*(2^a*3^b*z) := by rw [hz, Nat.pow_succ 3]; ac_rfl
  exact ⟨⟨_, e⟩, ⟨z, by omega⟩⟩

private theorem propagate_back (hu : 0 < u) (hv : u < v) (hn : value u v n ≠ 0)
    (hg : ∀ m t, m + t*(u+v) = n → t < r → 0 ∉ divValues u v m) :
    Corridor u v n r := by
  refine ⟨hg, ?_⟩
  intro m t
  induction t generalizing m with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    rintro rfl _
    exact hn
  | succ t ih =>
    intro he ht hz
    rw [Nat.succ_mul] at he
    have h₁ : m+(u+v)+t*(u+v) = n := by omega
    exact ih _ h₁ (by omega) ((real_step hu hv hz).2.2.mpr (hg _ _ h₁ (by omega)))

/-- A rectangle of depths `a,b` provides every radius `r` with
`r ≤ 2^(a+1)-2` and `r ≤ (3^(b+1)-3)/2`. -/
theorem rectangular_corridor (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hd : 2^a*3^b ∣ n) (hc : BoxClear u v n a b)
    (h₂ : r+2 ≤ 2^(a+1)) (h₃ : 2*r+3 ≤ 3^(b+1)) : Corridor u v n r := by
  induction r using Nat.strongRecOn generalizing a b n with
  | ind r ih =>
    apply propagate_back hu hv hc.top
    intro m t he ht hg
    cases a with
    | zero => simp at h₂; omega
    | succ a =>
      cases b with
      | zero => simp at h₃; omega
      | succ b =>
        obtain ⟨hn₂, hd₂⟩ := factors_two hd
        obtain ⟨hn₃, hd₃⟩ := factors_three hd
        rw [Nat.pow_succ 2 (a+1)] at h₂
        rw [Nat.pow_succ 3 (b+1)] at h₃
        rcases gate_cases hg with ⟨hm, hz⟩ | ⟨hm, hz⟩
        · obtain ⟨s, rfl⟩ := hp.1 t (by omega)
          rw [Nat.mul_assoc] at he
          have h := ih s (by omega) hd₂ hc.half (by omega)
            (by rw [Nat.pow_succ 3 (b+1)]; omega)
          exact h.2 (m/2) s (by omega) (by omega) hz
        · obtain ⟨s, rfl⟩ := hp.2 t (by omega)
          rw [Nat.mul_assoc] at he
          have ho : 3^(b+1)%2 = 1 := by rw [Nat.pow_mod]; simp
          have h := ih s (by omega) hd₃ hc.third
            (by rw [Nat.pow_succ 2 (a+1)]; omega) (by omega)
          exact h.2 (m/3) s (by omega) (by omega) hz

/-- If the supplied radius is larger than the delay permits, at least one
of the scaled heaps in the rectangle must be a true zero. -/
theorem rectangle_cover (hu : 0 < u) (hv : u < v) (hp : GoodStep (u+v))
    (hc : PaperBound u v c) (hs : c < r*(u+v)+v)
    (hl : r*(u+v)+v ≤ 2^a*3^b+1)
    (h₂ : r+2 ≤ 2^(a+1)) (h₃ : 2*r+3 ≤ 3^(b+1)) : RectCover u v a b := by
  intro x hx
  apply Classical.byContradiction
  intro he
  let n := x*(2^a*3^b)
  have hn : r*(u+v)+v ≤ n+1 :=
    Nat.le_trans hl (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hx) 1)
  have hb : BoxClear u v n a b := by
    intro i hi j hj hz
    have hf : n = x*(2^(a-i)*3^(b-j))*(2^i*3^j) := by
      calc
        n = x*(2^(a-i)*2^i * (3^(b-j)*3^j)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
        _ = _ := by ac_rfl
    rw [Nat.div_div_eq_div_mul, hf, Nat.mul_div_cancel _ (Nat.mul_pos
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))] at hz
    exact he ⟨a-i, by omega, b-j, by omega, hz⟩
  have hg := (rectangular_corridor hu hv hp (Nat.dvd_mul_left _ _) hb h₂ h₃).1
  let s := n - r*(u+v)
  have hn' : s + r*(u+v) = n := by unfold s; omega
  apply Nat.not_le.mpr hs
  apply track_bound hu hv hc (n := s) (by omega) _ (by rw [hn']; exact hb.top)
  intro j hj hj'
  refine hg _ (r-j) ?_ (by omega)
  rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hj']
  exact hn'

private theorem bracket {d q : Nat} (hd : 1 < d) (hq : 0 < q) :
    ∃ a, d^a ≤ q ∧ q < d^(a+1) := by
  suffices h : ∀ k, q < d^k → ∃ a, d^a ≤ q ∧ q < d^(a+1) from h q (Nat.lt_pow_self hd)
  intro k
  induction k with
  | zero => simp; omega
  | succ k ih =>
    intro h
    by_cases h₁ : q < d^k
    · exact ih h₁
    · exact ⟨k, by omega, h⟩

/-- The constant 15 ensures the first grid already has room for a seed.
It has no effect for the large delays required in either starred game. -/
def scale (v c : Nat) : Nat := max 15 ((c-v)/5 + 2)

/-- The largest multiplier in this rectangle is at most `2*scale²`.
Here `a,b` are the integer logarithms
of `scale` to base 2 and `2*scale` to base 3. -/
theorem small_rectangle (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) :
    ∃ a b, 2^a*3^b ≤ 2*(scale v c)^2 ∧ RectCover u v a b := by
  let r := (c-v)/5 + 1
  let q := scale v c
  have hq : 15 ≤ q := Nat.le_max_left _ _
  have hqr : r+1 ≤ q := Nat.le_max_right _ _
  obtain ⟨a, ha, ha'⟩ := bracket (by decide : 1 < 2) (by omega : 0 < q)
  obtain ⟨b, hb, hb'⟩ := bracket (by decide : 1 < 3) (by omega : 0 < 2*q)
  refine ⟨a, b, ?_, ?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul ha hb)
    rw [Nat.pow_two]
    exact Nat.le_of_eq (by unfold q; ac_rfl)
  · apply rectangle_cover (r := r) hu hv (by rw [h5]; exact good_five) hc
    · rw [h5]
      unfold r
      omega
    · have hl := Nat.mul_le_mul (Nat.le_of_lt ha') (Nat.le_of_lt hb')
      rw [Nat.pow_succ, Nat.pow_succ 3] at hl
      rw [show 2^a*2*(3^b*3) = 6*(2^a*3^b) by
        rw [show 6 = 2*3 by decide]; ac_rfl] at hl
      have hmin := Nat.mul_le_mul_left q (by omega : 30 ≤ 2*q)
      rw [h5]
      omega
    · omega
    · omega

/-- A quadratic denominator for the lower density of zeros on any positive
progression of multiples, valid for every finite prefix. -/
theorem quadratic_density (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) (hT : 0 < T) (N : Nat) :
    N / (6*(scale v c)^2) ≤ tally u v T N := by
  obtain ⟨a, b, hsize, hbox⟩ := small_rectangle hu hv h5 hc
  have hpos : 0 < 2^a*3^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [show 6*(scale v c)^2 = (2*(scale v c)^2)*3 by omega, ← Nat.div_div_eq_div_mul]
  exact Nat.le_trans (Nat.div_le_div_right
    (Nat.le_trans (Nat.div_le_div_left hsize hpos) (Nat.le_succ _))) (hbox.density hT N)

/-- The form applicable to the certified lower bounds for both starred games. -/
theorem quadratic_density_large (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) (hlarge : v+65 ≤ c) (hT : 0 < T) (N : Nat) :
    N / (6*((c-v)/5+2)^2) ≤ tally u v T N := by
  have hs : scale v c = (c-v)/5+2 := Nat.max_eq_right (by omega)
  simpa only [hs] using quadratic_density hu hv h5 hc hT N

end IMark.Long.MultipleDensity
