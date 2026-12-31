import IMark.Research.ComplexityRectangle

/-!
# A finite anti-periodicity test on every sequence of multiples

Suppose the game has a uniform delay `c`. The indicator of zero values at
`T, 2T, 3T, ...` cannot repeat with period `p` from index `a` all the way
to `2 * scale(v,c)^2 * (a+p)`. This finite obstruction holds uniformly
in the positive step `T`.

We include the short factor-counting argument behind the Morse–Hedlund
theorem to make the resulting linear witness length explicit.
-/

namespace IMark.Long.MultipleDensity

variable {u v x y c T a b p L m M i j : Nat}

/-- A word agrees at all pairs of positions distance `p` apart in the
closed interval from `a` through `M`. -/
def Repeats (P : Nat → Prop) (a M p : Nat) : Prop :=
  ∀ n, a ≤ n → n+p ≤ M → (P n ↔ P (n+p))

/-- A zero and a nonzero can both be found amongst the first boundedly
many multiples of each heap. The multiple with opposite status need
not be chosen uniformly in the heap. -/
theorem opposite_multiple (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) (hx : 0 < x) :
    ∃ d, 0 < d ∧ d ≤ 2*(scale v c)^2 ∧
      ¬ (value u v x = 0 ↔ value u v (x*d) = 0) := by
  obtain ⟨a, b, hvol, hbox⟩ := small_rectangle hu hv h5 hc
  by_cases hz : value u v x = 0
  · have hq : 15 ≤ scale v c := Nat.le_max_left _ _
    have hs := Nat.pow_le_pow_left hq 2
    refine ⟨2, by decide, by omega, ?_⟩
    intro h
    have hh := h.mp hz
    rw [Nat.mul_comm x 2] at hh
    exact Tracks.quotient_ne (Or.inl rfl) hx hh hz
  · obtain ⟨i, hi, j, hj, h⟩ := hbox x hx
    refine ⟨2^i*3^j, Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
        (Nat.pow_le_pow_right (by decide) hj)) hvol, ?_⟩
    exact fun e => hz (e.mpr h)

private theorem Repeats.iterate {P : Nat → Prop} (h : Repeats P a M p)
    (hx : a ≤ x) (hi : x+p*i ≤ M) : P x ↔ P (x+p*i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hi ⊢
    exact (ih (by omega)).trans (h _ (by omega) hi)

/-- A period cannot persist beyond an explicit linear multiple of its
start plus its length, even after sampling every `T`-th heap. -/
theorem no_long_period (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) (hT : 0 < T) (hp : 0 < p)
    (hM : 2*(scale v c)^2 * (a+p) ≤ M) :
    ¬ Repeats (fun n => value u v (T*n) = 0) a M p := by
  intro h
  let j := a/p+1
  let x := p*j
  have hx : 0 < x := Nat.mul_pos hp (Nat.succ_pos _)
  have hlo : a ≤ x := by
    have hi := Nat.div_add_mod a p
    have hm := Nat.mod_lt a hp
    unfold x j
    rw [Nat.mul_succ]
    omega
  have hhi : x ≤ a+p := by
    unfold x j
    rw [Nat.mul_succ]
    have ht := Nat.mul_div_le a p
    omega
  obtain ⟨d, hd, hm, he⟩ := opposite_multiple hu hv h5 hc (Nat.mul_pos hT hx)
  have htop : x*d ≤ M := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul hm hhi) hM
  have e : x + p*(j*(d-1)) = x*d := by
    rw [← Nat.mul_assoc, ← show x = p*j from rfl, Nat.mul_sub, Nat.mul_one]
    have hs := Nat.le_mul_of_pos_right x hd
    omega
  apply he
  rw [Nat.mul_assoc, ← e]
  exact h.iterate hlo (by rwa [e])

/-! ## A finite form of the factor-counting argument -/

variable {P : Nat → Prop} {xs : List Nat}

/-- Two starts have identical length-`L` factors in a binary word. -/
def SameBlock (P : Nat → Prop) (L x y : Nat) : Prop :=
  ∀ i < L, P (x+i) ↔ P (y+i)

/-- A list of `L+1` pairwise distinct factors can be witnessed by
starting positions between zero and `M` inclusive. -/
def Diverse (P : Nat → Prop) (L M : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = L+1 ∧ (∀ x ∈ xs, x ≤ M) ∧
    xs.Pairwise (fun x y => ¬ SameBlock P L x y)

private theorem SameBlock.short (h : SameBlock P (L+1) x y) : SameBlock P L x y :=
  fun i hi => h i (by omega)

private theorem unique (hd : xs.Pairwise (fun x y => ¬ SameBlock P L x y))
    (hx : x ∈ xs) (hy : y ∈ xs) (h : SameBlock P L x y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨hs, hd'⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact False.elim (hs y hy' h)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact False.elim (hs x hx' (fun i hi => (h _ hi).symm))
      · exact ih hd' hx' hy'

/-- If a common block uniquely determines its next bit, equal blocks
force a period all the way to the end of the test interval. -/
private theorem forced_period
    (next : ∀ x y, x ≤ M → y ≤ M → SameBlock P L x y → SameBlock P (L+1) x y)
    (hxy : x < y) (he : SameBlock P (L+1) x y) : Repeats P x M (y-x) := by
  have run (t : Nat) (ht : y+t ≤ M) : SameBlock P (L+1) (x+t) (y+t) := by
    induction t with
    | zero => simpa using he
    | succ t ih =>
      apply next _ _ (by omega) ht
      intro i hi
      have h := ih (by omega) (i+1) (by omega)
      rwa [show x+(t+1)+i = x+t+(i+1) by omega,
        show y+(t+1)+i = y+t+(i+1) by omega]
  intro n hn hn'
  have h := run (n-x) (by omega) 0 (by omega)
  rwa [show x+(n-x)+0 = n by omega, show y+(n-x)+0 = n+(y-x) by omega] at h

/-- Either some period persists in the test interval, or `L+1` distinct
length-`L` blocks have already appeared there. The starts alone are
bounded by `M`; their final bits may occur as late as `M+L-1`. -/
theorem finite_morse_hedlund (hsize : L ≤ M)
    (hn : ∀ a p, 0 < p → a+p ≤ L → ¬ Repeats P a M p) : Diverse P L M := by
  induction L with
  | zero => exact ⟨[0], rfl, by simp, by simp⟩
  | succ L ih =>
    obtain ⟨xs, hlen, hmax, hd⟩ := ih (by omega)
      (fun a p hp h => hn a p hp (by omega))
    by_cases h : ∃ y ≤ M, ∀ x ∈ xs, ¬ SameBlock P (L+1) y x
    · obtain ⟨y, hy, hy'⟩ := h
      refine ⟨y::xs, by simp [hlen], ?_, List.pairwise_cons.mpr ⟨hy', ?_⟩⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hs
        · exact hy
        · exact hmax z hs
      · exact hd.imp (fun hshort hlong => hshort hlong.short)
    have represented (y : Nat) (hy : y ≤ M) : ∃ x ∈ xs, SameBlock P (L+1) y x := by
      apply Classical.byContradiction
      intro hnone
      exact h ⟨y, hy, fun x hx he => hnone ⟨x, hx, he⟩⟩
    have next (x y : Nat) (hx : x ≤ M) (hy : y ≤ M) (e : SameBlock P L x y) :
        SameBlock P (L+1) x y := by
      obtain ⟨s, hs, ex⟩ := represented x hx
      obtain ⟨t, ht, ey⟩ := represented y hy
      have st := unique hd hs ht (fun i hi =>
        ((ex.short i hi).symm.trans (e i hi)).trans (ey.short i hi))
      subst t
      exact fun i hi => (ex i hi).trans (ey i hi).symm
    refine ⟨List.range (L+2), List.length_range, ?_, ?_⟩
    · intro x hx
      have := List.mem_range.mp hx
      omega
    · rw [List.pairwise_iff_getElem]
      intro i j _ hj hij
      simp only [List.length_range] at hj
      simp only [List.getElem_range]
      exact fun he => hn i (j-i) (by omega) (by omega) (forced_period next hij he)

/-- The multiplicative density obstruction gives a lower bound on the
number of distinct outcome factors in every sampled suffix, with an
explicit finite horizon. The start of that suffix is `s`. -/
theorem many_sampled_blocks (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) (hT : 0 < T) (s L : Nat) :
    Diverse (fun i => value u v (T*(s+i)) = 0) L (2*(scale v c)^2*(s+L)) := by
  have hq : 15 ≤ scale v c := Nat.le_max_left _ _
  have hM : 0 < 2*(scale v c)^2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  apply finite_morse_hedlund (Nat.le_trans (Nat.le_add_left L s) (Nat.le_mul_of_pos_left _ hM))
  intro a p hp ha h
  apply no_long_period hu hv h5 hc hT hp
    (a := s+a) (M := s + 2*(scale v c)^2*(s+L))
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : s+a+p ≤ s+L))
      (Nat.le_add_left _ _)
  intro n hlo hhi
  have ht := h (n-s) (by omega) (by omega)
  dsimp only at ht
  rwa [show s+(n-s) = n by omega, show s+(n-s+p) = n+p by omega] at ht

end IMark.Long.MultipleDensity
