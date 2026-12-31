import IMark.LongGame

/-!
# Zero propagation for two subtractions and exact division by 2 or 3

A zero at `n` forces nonzeros at `n+u` and `n+v`, and hence another
zero at `n+(u+v)` unless an exact division there leads to a true zero.
The arguments below give necessary conditions for a uniform bound.
-/

namespace IMark.Long.Tracks

variable {u v a n m k c : Nat} {f : Nat → Nat}

theorem zero_iff (hf : Follows u v a f) (hm : a + v ≤ m) :
    f m = 0 ↔ f (m - v) ≠ 0 ∧ f (m - u) ≠ 0 ∧ 0 ∉ divValues u v m := by
  rw [hf m hm, mex_eq_zero_iff]
  simp [eq_comm]

theorem real_zero_iff (hu : 0 < u) (hv : u < v) (hm : v ≤ m) :
    value u v m = 0 ↔
      value u v (m - v) ≠ 0 ∧ value u v (m - u) ≠ 0 ∧ 0 ∉ divValues u v m :=
  zero_iff (real_follows hu hv 0) (by omega)

private theorem follower_ne {q : Nat} (hz : value u v m = 0) (hq : q ∈ moves u v m) :
    value u v q ≠ 0 := by
  rw [value_eq, mex_eq_zero_iff] at hz
  exact fun h => hz (List.mem_map.mpr ⟨q, hq, h⟩)

theorem sub_u_ne (hu : 0 < u) (hm : u ≤ m) (hz : value u v m = 0) :
    value u v (m - u) ≠ 0 := by
  apply follower_ne hz
  unfold moves
  split <;> simp [IMark.moves, hu, hm]

theorem sub_v_ne (hv : 0 < v) (hm : v ≤ m) (hz : value u v m = 0) :
    value u v (m - v) ≠ 0 := by
  apply follower_ne hz
  simp [moves, hv, hm]

theorem add_u_ne (hu : 0 < u) (hz : value u v n = 0) : value u v (n + u) ≠ 0 := by
  intro h
  exact sub_u_ne hu (by omega) h (by simpa using hz)

theorem add_v_ne (hv : 0 < v) (hz : value u v n = 0) : value u v (n + v) ≠ 0 := by
  intro h
  exact sub_v_ne hv (by omega) h (by simpa using hz)

/-- Propagation in a trace once both intermediate positions are updated. -/
theorem step (hu : 0 < u) (hv : u < v) (hf : Follows u v a f)
    (hm : a + v ≤ n + u) (hz : f n = 0) :
    f (n + u) ≠ 0 ∧ f (n + v) ≠ 0 ∧
    (f (n + (u + v)) = 0 ↔ 0 ∉ divValues u v (n + (u + v))) := by
  have h₁ : f (n + u) ≠ 0 := by
    intro h
    exact ((zero_iff hf hm).mp h).2.1 (by simpa using hz)
  have h₂ : f (n + v) ≠ 0 := by
    intro h
    exact ((zero_iff hf (by omega)).mp h).1 (by simpa using hz)
  refine ⟨h₁, h₂, ?_⟩
  rw [zero_iff hf (by omega), show n + (u + v) - v = n + u by omega,
    show n + (u + v) - u = n + v by omega]
  simp [h₁, h₂]

/-- The true game propagates even when the first intermediate heap is small. -/
theorem real_step (hu : 0 < u) (hv : u < v) (hz : value u v n = 0) :
    value u v (n + u) ≠ 0 ∧ value u v (n + v) ≠ 0 ∧
    (value u v (n + (u + v)) = 0 ↔ 0 ∉ divValues u v (n + (u + v))) := by
  have h₁ := add_u_ne hu hz
  have h₂ := add_v_ne (by omega) hz
  refine ⟨h₁, h₂, ?_⟩
  rw [real_zero_iff hu hv (by omega), show n + (u + v) - v = n + u by omega,
    show n + (u + v) - u = n + v by omega]
  simp [h₁, h₂]

theorem propagate (hu : 0 < u) (hv : u < v) (hf : Follows u v a f)
    (hm : a + v ≤ n + u) (hz : f n = 0)
    (hfree : ∀ j, 0 < j → j ≤ k → 0 ∉ divValues u v (n + j * (u + v))) :
    f (n + k * (u + v)) = 0 := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hprev := ih fun j hj hk => hfree j hj (by omega)
    have hnext := hfree (k+1) (by omega) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc] at hnext ⊢
    exact (step hu hv hf (by omega) hprev).2.2.mpr hnext

theorem real_legal (hu : 0 < u) (hv : u < v) (a : Nat) : Legal u v a (value u v) := by
  refine ⟨real_follows hu hv _, ?_⟩
  intro m _ _
  have sub : List.range (value u v m) ⊆ (moves u v m).map (value u v) := by
    intro i hi
    apply mem_of_lt_mex
    have ht := List.mem_range.mp hi
    rwa [value_eq u v m] at ht
  simpa using List.nodup_range.length_le_of_subset sub

private theorem zeros_legal (hu : 0 < u) (hv : u < v) (a : Nat) :
    Legal u v a (guess u v a 0) := by
  constructor
  · intro m hm
    rw [guess, ite_eq_left ⟨hu, hv, hm⟩]
  · intro m _ hm
    rw [guess, ite_eq_right (by omega)]
    exact Nat.zero_le _

/-- End an all-zero seed at `n`. Only the last true value must be nonzero,
and only the positions strictly after `n` need the division hypothesis. -/
theorem track_bound (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hn : v ≤ n + 1)
    (hfree : ∀ j, 0 < j → j ≤ k → 0 ∉ divValues u v (n + j * (u + v)))
    (hlast : value u v (n + k * (u + v)) ≠ 0) :
    k * (u + v) + v ≤ c := by
  let b := n + 1 - v
  have hb : b + v = n + 1 := by unfold b; omega
  have hf := zeros_legal hu hv b
  have hz : guess u v b 0 n = 0 := by rw [guess, ite_eq_right (by omega)]
  have h := propagate hu hv hf.1 (by omega) hz hfree
  by_cases hle : b + c ≤ n + k * (u + v)
  · exact False.elim (hlast ((hc.tail hu hv hf (real_legal hu hv b) hle).symm.trans h))
  omega

/-- Two tracks separated by a legal subtraction cannot both end in a true
zero, so division data alone suffice in this case. -/
theorem twin_bound {s : Nat} (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hn : v ≤ n + 1) (hs : s = u ∨ s = v)
    (h₀ : ∀ j, 0 < j → j ≤ k → 0 ∉ divValues u v (n + j * (u + v)))
    (h₁ : ∀ j, 0 < j → j ≤ k → 0 ∉ divValues u v (n + s + j * (u + v))) :
    k * (u + v) + v ≤ c := by
  by_cases hz : value u v (n + k * (u + v)) = 0
  · apply track_bound hu hv hc (by omega) h₁
    rw [Nat.add_right_comm]
    rcases hs with rfl | rfl
    · exact add_u_ne hu hz
    · exact add_v_ne (by omega) hz
  exact track_bound hu hv hc hn h₀ hz

/-! ## Local obstructions to an isolated zero -/

theorem gate_cases (h : 0 ∈ divValues u v m) :
    (2 ∣ m ∧ value u v (m / 2) = 0) ∨ (3 ∣ m ∧ value u v (m / 3) = 0) := by
  obtain ⟨q, hq, hz⟩ := List.mem_map.mp h
  obtain ⟨d, hd, _, _, hdvd, rfl⟩ := mem_divisions.mp hq
  simp at hd
  rcases hd with rfl | rfl
  · exact Or.inl ⟨hdvd, hz⟩
  · exact Or.inr ⟨hdvd, hz⟩

theorem gate_dvd (h : 0 ∈ divValues u v m) : 2 ∣ m ∨ 3 ∣ m :=
  (gate_cases h).imp And.left And.left

theorem gate_of_ne (hu : 0 < u) (hv : u < v) (hm : v ≤ m)
    (h : value u v m ≠ 0) (h₁ : value u v (m - v) ≠ 0)
    (h₂ : value u v (m - u) ≠ 0) : 0 ∈ divValues u v m := by
  by_cases he : 0 ∈ divValues u v m
  · exact he
  exact False.elim (h ((real_zero_iff hu hv hm).mpr ⟨h₁, h₂, he⟩))

/-- Two forced divisions determine the residue of `m` and leave `m+5` free.
In the residue 1 case the quotients at `m+5` immediately follow zeros. -/
theorem step14 (hm : 2 ≤ m) (hz : value 1 4 m = 0)
    (hl : value 1 4 (m - 2) ≠ 0) (h₂ : value 1 4 (m + 2) ≠ 0)
    (h₃ : value 1 4 (m + 3) ≠ 0) :
    (m % 6 = 0 ∨ m % 6 = 1) ∧ value 1 4 (m + 5) = 0 := by
  have h₁ := add_u_ne (by decide) hz
  have hprev := sub_u_ne (by decide) (by omega) hz
  have g₂ := gate_of_ne (by decide) (by decide) (by omega) h₂
    (by rwa [show m + 2 - 4 = m - 2 by omega]) (by simpa using h₁)
  have g₃ := gate_of_ne (by decide) (by decide) (by omega) h₃
    (by rwa [show m + 3 - 4 = m - 1 by omega]) (by simpa using h₂)
  have d₂ := gate_dvd g₂
  have d₃ := gate_dvd g₃
  refine ⟨by omega, (real_step (by decide) (by decide) hz).2.2.mpr ?_⟩
  intro g₅
  rcases gate_cases g₅ with ⟨h, z⟩ | ⟨h, z⟩
  · rcases gate_cases g₃ with ⟨_, z₃⟩ | ⟨_, _⟩
    · apply add_u_ne (by decide) z₃
      rwa [show (m+3)/2 + 1 = (m+(1+4))/2 by omega]
    · omega
  · rcases gate_cases g₂ with ⟨_, _⟩ | ⟨_, z₂⟩
    · omega
    · apply add_u_ne (by decide) z₂
      rwa [show (m+2)/3 + 1 = (m+(1+4))/3 by omega]

/-- A zero for (1,4) needs a nearby zero at one of six offsets. -/
theorem obstruction14 (hm : 2 ≤ m) (hl : value 1 4 (m - 2) ≠ 0)
    (h₂ : value 1 4 (m + 2) ≠ 0) (h₃ : value 1 4 (m + 3) ≠ 0)
    (h₇ : value 1 4 (m + 7) ≠ 0) (h₈ : value 1 4 (m + 8) ≠ 0)
    (h₁₂ : value 1 4 (m + 12) ≠ 0) : value 1 4 m ≠ 0 := by
  intro hz
  obtain ⟨r, z₅⟩ := step14 hm hz hl h₂ h₃
  obtain ⟨r₅, z₁₀⟩ := step14 (by omega) z₅ (by simpa using h₃) h₇ h₈
  have h₁₁ := add_u_ne (by decide) z₁₀
  have g := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h₁₂
    (by simpa using h₈) (by simpa using h₁₁))
  omega

/-- A zero for (2,3) needs a nearby zero at one of five offsets. -/
theorem obstruction23 (hm : 2 ≤ m) (hl : value 2 3 (m - 1) ≠ 0)
    (h₁ : value 2 3 (m + 1) ≠ 0) (h₄ : value 2 3 (m + 4) ≠ 0)
    (h₆ : value 2 3 (m + 6) ≠ 0) (h₉ : value 2 3 (m + 9) ≠ 0) :
    value 2 3 m ≠ 0 := by
  intro hz
  have hprev := sub_u_ne (by decide) hm hz
  have h₂ := add_u_ne (by decide) hz
  have h₃ := add_v_ne (by decide) hz
  have d₁ := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h₁
    (by rwa [show m + 1 - 3 = m - 2 by omega])
    (by rwa [show m + 1 - 2 = m - 1 by omega]))
  have d₄ := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h₄
    (by simpa using h₁) (by simpa using h₂))
  have d₆ := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h₆
    (by simpa using h₃) (by simpa using h₄))
  have z₅ : value 2 3 (m + 5) = 0 := by
    apply (real_step (by decide) (by decide) hz).2.2.mpr
    intro g
    have d₅ := gate_dvd g
    omega
  have h₇ := add_u_ne (by decide) z₅
  have d₉ := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h₉
    (by simpa using h₆) (by simpa using h₇))
  omega

/-! ## Two zero classes modulo five -/

variable {r A B w d q : Nat}

/-- The two residues `r-u` and `r+u` modulo five. -/
def flank (u x r : Nat) : Prop := (x + u) % 5 = r % 5 ∨ x % 5 = (r + u) % 5

/-- Only the two indicated classes are prescribed on the inclusive interval. -/
def Pattern (u v A B r : Nat) : Prop :=
  ∀ x, A ≤ x → x ≤ B → flank u x r → value u v x = 0

/-- A zero at `q` requires another zero near it whose double lies in a
flanking residue class of `2*q`. The same then holds for triples since
`3 ≡ -2` modulo five. -/
def Neighbour (u v w : Nat) : Prop :=
  ∀ q, 2 ≤ q → (∀ x, q ≤ x + 2 → x ≤ q + w →
    flank u (2*x) (2*q) → value u v x ≠ 0) → value u v q ≠ 0

theorem neighbour14 : Neighbour 1 4 12 := by
  intro q hq hn
  apply obstruction14 hq
  all_goals apply hn <;> (try unfold flank) <;> omega

theorem neighbour23 : Neighbour 2 3 9 := by
  intro q hq hn
  apply obstruction23 hq
  all_goals apply hn <;> (try unfold flank) <;> omega

theorem quotient_ne (hd : d = 2 ∨ d = 3) (hq : 0 < q) (hz : value u v (d*q) = 0) :
    value u v q ≠ 0 := by
  have hd' : d ∈ [2,3] := by simpa using hd
  have hq' : q ∈ divisions [2,3] (d*q) :=
    mem_divisions.mpr ⟨d, hd', by omega, Nat.mul_pos (by omega) hq, ⟨q, rfl⟩,
      Nat.mul_div_cancel_left q (by omega)⟩
  apply follower_ne hz
  unfold moves IMark.moves
  split <;> split <;> simp [hq']

private theorem gate_multiple (h : 0 ∈ divValues u v m) :
    ∃ d q, (d = 2 ∨ d = 3) ∧ m = d*q ∧ value u v q = 0 := by
  rcases gate_cases h with ⟨hd, hz⟩ | ⟨hd, hz⟩
  · exact ⟨2, m/2, Or.inl rfl, by omega, hz⟩
  · exact ⟨3, m/3, Or.inr rfl, by omega, hz⟩

/-- An interior point in the middle class cannot have a zero division
follower. The left margin also rules out the exceptional heap `d*0`. -/
theorem Pattern.no_gate (hp : Pattern u v A B r) (hn : Neighbour u v w)
    (hl : A + 7 ≤ m) (hr : m + 3*w ≤ B) (hmod : m % 5 = r % 5) :
    0 ∉ divValues u v m := by
  intro g
  obtain ⟨d, q, hd, rfl, hz⟩ := gate_multiple g
  have hq : 3 ≤ q := by rcases hd with rfl | rfl <;> omega
  refine hn q (by omega) ?_ hz
  intro x hlo hhi hx
  apply quotient_ne hd (by omega)
  apply hp
  · rcases hd with rfl | rfl <;> omega
  · rcases hd with rfl | rfl <;> omega
  · unfold flank at hx ⊢
    rcases hd with rfl | rfl <;> omega

/-- A uniform convergence bound controls the length of every such interval. -/
theorem Pattern.bound (hp : Pattern u v A B r) (hn : Neighbour u v w)
    (hu : 0 < u) (hv : u < v) (h5 : u + v = 5) (hc : PaperBound u v c) :
    B < A + c + 8 + 3*w := by
  by_cases h : B < A + c + 8 + 3*w
  · exact h
  let k := (c + 5 - v) / 5
  let n := A + v - 1 + (r + 5 - (A + v - 1) % 5) % 5
  have hlo : A + v ≤ n + 1 := by unfold n; omega
  have hhi : n ≤ A + v + 3 := by unfold n; omega
  have hr : n % 5 = r % 5 := by unfold n; omega
  have hi : n + k * 5 + 3*w ≤ B := by unfold k; omega
  have hg : ∀ j, 0 < j → j ≤ k → 0 ∉ divValues u v (n + j * (u + v)) := by
    intro j hj hj'
    rw [h5]
    apply hp.no_gate hn <;> omega
  have hlast : value u v (n + k * (u + v)) ≠ 0 := by
    intro hz
    apply sub_u_ne hu (by omega) hz
    rw [h5]
    apply hp
    · omega
    · omega
    · unfold flank
      omega
  have hc' := track_bound hu hv hc (by omega) hg hlast
  rw [h5] at hc'
  unfold k at hc'
  omega

theorem bound14 (hc : PaperBound 1 4 c) (hp : Pattern 1 4 A B r) :
    B < A + c + 44 := by
  have := hp.bound neighbour14 (by decide) (by decide) rfl hc
  omega

theorem bound23 (hc : PaperBound 2 3 c) (hp : Pattern 2 3 A B r) :
    B < A + c + 35 := by
  have := hp.bound neighbour23 (by decide) (by decide) rfl hc
  omega

/-- The phase and the starting point are allowed to depend on the length.
This condition is not asserted to hold for either game. -/
def ArbitrarilyLong (u v : Nat) : Prop :=
  ∀ L, ∃ A r, Pattern u v A (A + L) r

theorem no_bound14 (h : ArbitrarilyLong 1 4) : ¬ ∃ c, PaperBound 1 4 c := by
  rintro ⟨c, hc⟩
  obtain ⟨A, r, hp⟩ := h (c + 44)
  have := bound14 hc hp
  omega

theorem no_bound23 (h : ArbitrarilyLong 2 3) : ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c, hc⟩
  obtain ⟨A, r, hp⟩ := h (c + 35)
  have := bound23 hc hp
  omega

end IMark.Long.Tracks
