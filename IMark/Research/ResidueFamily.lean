import IMark.LongGame

/-!
# Residue classes obstructing uniform convergence

For two subtraction steps `0 < u < v`, the sum `p = u + v` is useful
even when the true Grundy sequence has no known eventual period.
A guessed zero at `m` prevents guessed zeros at `m+u` and `m+v`.
If no true division option at `m+p` is zero, the guessed zero therefore
reappears at `m+p`. This gives a finite lower-bound test and, when
iterated forever against a nonzero class, a non-convergence theorem.

The game definitions below permit any finite list of exact divisors.
`paperBound_23` identifies the specialization with the existing model.
-/

namespace IMark.Residue

variable {u v a m q c i : Nat} {D : List Nat} {f g : Nat → Nat}

/-- Subtract either step or divide by a legal member of `D`. -/
def moves (u v : Nat) (D : List Nat) (m : Nat) : List Nat :=
  let rest := IMark.moves u D m
  if 0 < v ∧ v ≤ m then (m - v) :: rest else rest

theorem smaller (h : q ∈ moves u v D m) : q < m := by
  simp only [moves] at h
  split at h
  · rcases List.mem_cons.mp h with he | h'
    · omega
    · exact move_lt h'
  · exact move_lt h

/-- The full Sprague–Grundy value. -/
def value (u v : Nat) (D : List Nat) (m : Nat) : Nat :=
  mex ((moves u v D m).attach.map fun x => value u v D x.val)
termination_by m
decreasing_by exact smaller x.property

theorem value_eq (u v : Nat) (D : List Nat) (m : Nat) :
    value u v D m = mex ((moves u v D m).map (value u v D)) := by
  rw [value]
  simp

def divValues (u v : Nat) (D : List Nat) (m : Nat) : List Nat :=
  (divisions D m).map (value u v D)

def Follows (u v : Nat) (D : List Nat) (a : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, a + v ≤ m →
    f m = mex (f (m - v) :: f (m - u) :: divValues u v D m)

def Legal (u v : Nat) (D : List Nat) (a : Nat) (f : Nat → Nat) : Prop :=
  Follows u v D a f ∧ ∀ m, a ≤ m → m < a + v → f m ≤ (moves u v D m).length

/-- The pairwise legal-seed convention of Nivasch–Rubinstein §2. -/
def PaperBound (u v : Nat) (D : List Nat) (c : Nat) : Prop :=
  v ≤ c ∧ ∀ a f g, Legal u v D a f → Legal u v D a g →
    ∀ m, a + c ≤ m → m < a + c + v → f m = g m

theorem value_23 (u v : Nat) : value u v [2,3] = Long.value u v := by
  funext m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [value_eq, Long.value_eq]
    apply congrArg mex
    exact List.map_congr_left fun q hq => ih q (smaller hq)

theorem paperBound_23 (u v c : Nat) :
    PaperBound u v [2,3] c ↔ Long.PaperBound u v c := by
  unfold PaperBound Legal Follows divValues
  rw [value_23]
  rfl

theorem true_legal (hu : 0 < u) (hv : u < v) (D : List Nat) (a : Nat) :
    Legal u v D a (value u v D) := by
  constructor
  · intro m hm
    rw [value_eq u v D m]
    simp [moves, IMark.moves, hu, show u ≤ m by omega, show 0 < v by omega,
      show v ≤ m by omega, divValues]
  · intro m _ _
    have sub : List.range (value u v D m) ⊆ (moves u v D m).map (value u v D) := by
      intro j hj
      apply mem_of_lt_mex
      rw [← value_eq]
      exact List.mem_range.mp hj
    simpa using List.nodup_range.length_le_of_subset sub

theorem PaperBound.tail (h : PaperBound u v D c) (hu : 0 < u) (hv : u < v)
    (hf : Legal u v D a f) (hg : Legal u v D a g) (hm : a + c ≤ m) : f m = g m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hwin : m < a + c + v
    · exact h.2 _ _ _ hf hg _ hm hwin
    rw [hf.1 m (by omega), hg.1 m (by omega), ih (m-v) (by omega) (by omega),
      ih (m-u) (by omega) (by omega)]

/-- Start with a zero followed by `v-1` ones. -/
def pulse (u v : Nat) (D : List Nat) (a m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a + v ≤ m then
    mex (pulse u v D a (m-v) :: pulse u v D a (m-u) :: divValues u v D m)
  else if m = a then 0 else 1
termination_by m

theorem pulse_legal (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (D : List Nat) :
    Legal u v D a (pulse u v D a) := by
  constructor
  · intro m hm
    rw [pulse, ite_eq_left ⟨hu, hv, hm⟩]
  · intro m hm htop
    rw [pulse, ite_eq_right (by omega)]
    simp only [moves, ite_eq_left (show 0 < v ∧ v ≤ m by omega), List.length_cons]
    split <;> omega

/-- A single arithmetic progression of tests on the true division options
is enough. No information about other division options is required. -/
theorem pulse_zero (hu : 0 < u) (hv : u < v)
    (hoff : ∀ j, 0 < j → j ≤ i → 0 ∉ divValues u v D (a + j * (u+v))) :
    pulse u v D a (a + i * (u+v)) = 0 := by
  induction i with
  | zero => simp only [Nat.zero_mul, Nat.add_zero]; rw [pulse, ite_eq_right (by omega)]; simp
  | succ i ih =>
    have hz := ih fun j hj he => hoff j hj (by omega)
    have hn := hoff (i+1) (by omega) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc] at hn ⊢
    let n := a + i * (u+v)
    have ha : a ≤ n := Nat.le_add_right _ _
    have hv' : pulse u v D a (n+v) ≠ 0 := by
      rw [pulse, ite_eq_left ⟨hu, hv, by omega⟩, ne_eq, mex_eq_zero_iff, Nat.add_sub_cancel]
      simp [n, hz]
    have hu' : pulse u v D a (n+u) ≠ 0 := by
      by_cases h : a + v ≤ n + u
      · rw [pulse, ite_eq_left ⟨hu, hv, h⟩, ne_eq, mex_eq_zero_iff, Nat.add_sub_cancel]
        simp [n, hz]
      · rw [pulse, ite_eq_right (by omega), ite_eq_right (by omega)]
        decide
    change pulse u v D a (n + (u+v)) = 0
    rw [pulse, ite_eq_left ⟨hu, hv, by omega⟩, mex_eq_zero_iff,
      show n + (u+v) - v = n + u by omega, show n + (u+v) - u = n + v by omega]
    simp only [List.mem_cons, not_or]
    exact ⟨Ne.symm hu', Ne.symm hv', hn⟩

/-- A quantitative obstruction using only the true game. -/
theorem bound_of_gap (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hoff : ∀ j, 0 < j → j ≤ i → 0 ∉ divValues u v D (a + j * (u+v)))
    (hne : value u v D (a + i * (u+v)) ≠ 0) (h : PaperBound u v D c) :
    i * (u+v) < c := by
  by_cases hc : c ≤ i * (u+v)
  · have he := h.tail hu hv (true_legal hu hv D a) (pulse_legal hu hv ha D)
      (m := a + i * (u+v)) (by omega)
    exact False.elim (hne (he.trans (pulse_zero hu hv hoff)))
  omega

theorem no_bound_of_progression (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hoff : ∀ j, 0 ∉ divValues u v D (a + j * (u+v)))
    (hne : ∀ j, value u v D (a + j * (u+v)) ≠ 0) (c : Nat) :
    ¬ PaperBound u v D c := by
  intro h
  have hi := bound_of_gap hu hv ha (fun j _ _ => hoff j) (hne c) h
  have hp := Nat.mul_le_mul_left c (show 1 ≤ u+v by omega)
  omega

/-! ## Certifying partial outcome information -/

variable {p M δ d r : Nat} {Z N : Nat → Prop}

/-- A pair of partial claims about the zero and nonzero positions. It
suffices to cover all followers of a claimed zero, and one follower of
each claimed nonzero. Unlabelled positions can be left unresolved. -/
theorem certify (hz : ∀ m, Z m → ∀ q ∈ moves u v D m, N q)
    (hn : ∀ m, N m → ∃ q ∈ moves u v D m, Z q) (m : Nat) :
    (Z m → value u v D m = 0) ∧ (N m → value u v D m ≠ 0) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [value_eq u v D m, ne_eq, mex_eq_zero_iff]
    constructor
    · intro hm h
      obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      exact (ih q (smaller hq)).2 (hz m hm q hq) he
    · intro hm h
      obtain ⟨q, hq, he⟩ := hn m hm
      exact h (List.mem_map.mpr ⟨q, hq, (ih q (smaller hq)).1 he⟩)

/-- Subtraction conditions for a pattern with one exceptional heap
`M` at which the move to `p` by division enforces a nonzero value. -/
def SubPattern (u v M : Nat) (Z N : Nat → Prop) : Prop :=
  ∀ m, (Z m → (u ≤ m → N (m-u)) ∧ (v ≤ m → N (m-v))) ∧
    (N m → m = M ∨ (u ≤ m ∧ Z (m-u)) ∨ (v ≤ m ∧ Z (m-v)))

theorem certify_steps (hu : 0 < u) (hv : u < v)
    (hex : N M → ∃ q ∈ divisions D M, Z q)
    (hsub : SubPattern u v M Z N)
    (hdiv : ∀ d ∈ D, ∀ q, 0 < q → Z (d*q) → N q) (m : Nat) :
    (Z m → value u v D m = 0) ∧ (N m → value u v D m ≠ 0) := by
  apply certify
  · intro x hx y hy
    have hy' : (v ≤ x ∧ y = x-v) ∨ (u ≤ x ∧ y = x-u) ∨ y ∈ divisions D x := by
      simp only [moves, IMark.moves, show 0 < v by omega, hu, true_and] at hy
      split at hy <;> split at hy <;> simp_all only [List.mem_cons] <;> grind
    rcases hy' with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ | h
    · exact (hsub x).1 hx |>.2 hl
    · exact (hsub x).1 hx |>.1 hl
    · obtain ⟨b, hb, _, hx', hbx, rfl⟩ := mem_divisions.mp h
      have he := Nat.mul_div_cancel' hbx
      apply hdiv b hb
      · exact Nat.div_pos (Nat.le_of_dvd hx' hbx) (by omega)
      · rwa [he]
  · intro x hx
    have mem (y : Nat) (h : (v ≤ x ∧ y = x-v) ∨ (u ≤ x ∧ y = x-u) ∨
        y ∈ divisions D x) : y ∈ moves u v D x := by
      simp only [moves, IMark.moves, show 0 < v by omega, hu, true_and]
      split <;> split <;> grind
    rcases (hsub x).2 hx with rfl | ⟨hl, hz⟩ | ⟨hl, hz⟩
    · obtain ⟨q, hq, hz⟩ := hex hx
      exact ⟨q, mem q (.inr (.inr hq)), hz⟩
    · exact ⟨_, mem _ (.inr (.inl ⟨hl, rfl⟩)), hz⟩
    · exact ⟨_, mem _ (.inl ⟨hl, rfl⟩), hz⟩

theorem certify_pattern (hu : 0 < u) (hv : u < v) (hp : p = u+v)
    (hδ : δ ∈ D) (hd : 1 < δ) (hM : M = p*δ) (hpz : Z p)
    (hsub : SubPattern u v M Z N)
    (hdiv : ∀ d ∈ D, ∀ q, 0 < q → Z (d*q) → N q) (m : Nat) :
    (Z m → value u v D m = 0) ∧ (N m → value u v D m ≠ 0) := by
  refine certify_steps hu hv ?_ hsub hdiv m
  intro _
  refine ⟨p, ?_, hpz⟩
  rw [hM]
  exact mem_divisions.mpr ⟨δ, hδ, hd, Nat.mul_pos (by omega) (by omega),
    Nat.dvd_mul_left _ _, Nat.mul_div_cancel _ (by omega)⟩

/-- A tail class of true nonzeros whose possible division predecessors
also have nonzero value gives a permanent obstruction. The bound on
division predecessors only has to hold beyond a finite threshold. -/
theorem no_bound_of_class (hu : 0 < u) (hv : u < v) (hp : p = u+v)
    (hD : D ≠ []) (hr : r < p) (M : Nat)
    (hn : ∀ m, M ≤ m → m % p = r → value u v D m ≠ 0)
    (hd : ∀ d ∈ D, ∀ q, M ≤ q → (d*q) % p = r → value u v D q ≠ 0)
    (c : Nat) : ¬ PaperBound u v D c := by
  let k := M * D.max hD + M + v
  let b := r + k * p
  have hk : k ≤ k * p := by simpa using Nat.mul_le_mul_left k (show 1 ≤ p by omega)
  have hb : M * D.max hD + M + v ≤ b := by unfold b; omega
  have hc (j : Nat) : (b + j * (u+v)) % p = r := by
    unfold b
    rw [← hp, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hr]
  apply no_bound_of_progression hu hv (show v ≤ b by omega)
  · intro j h
    obtain ⟨q, hq, hz⟩ := List.mem_map.mp h
    obtain ⟨d, hdim, hbig, _, hdm, rfl⟩ := mem_divisions.mp hq
    apply hd d hdim _ _ _ hz
    · apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      have hle := Nat.mul_le_mul_left M (show d ≤ D.max hD from List.le_max_of_mem hdim)
      omega
    · rw [Nat.mul_div_cancel' hdm, hc]
  · exact fun j => hn _ (by omega) (hc j)

/-! ## Residue arithmetic at the transition -/

/-- A different set of marked residue classes may be used before and
after a threshold `M` divisible by the period. -/
def phases (p M : Nat) (A B : Nat → Prop) (m : Nat) : Prop :=
  (m < M ∧ A (m % p)) ∨ (M ≤ m ∧ B (m % p))

private theorem sub_cases {s : Nat} (hs : s < p) (hM : M % p = 0) (m : Nat) :
    s ≤ m →
    (s ≤ m % p ∧ (m-s) % p + s = m % p ∧ (M ≤ m → M ≤ m-s)) ∨
    (m % p < s ∧ (m-s) % p + s = m % p + p ∧ (m % p = 0 → M < m → M ≤ m-s)) := by
  intro hsm
  have hm := Nat.mod_lt m (by omega : 0 < p)
  have ht := Nat.mod_lt (m-s) (by omega : 0 < p)
  have he := Nat.add_mod_eq_sub (a := m-s) (b := s) (c := p)
  rw [Nat.sub_add_cancel hsm, Nat.mod_eq_of_lt hs] at he
  have hlow (h : M ≤ m) : (m-M) % p = m % p := by
    calc
      _ = (m-M + M % p) % p := by rw [hM, Nat.add_zero]
      _ = _ := by rw [Nat.add_mod_mod, Nat.sub_add_cancel h]
  by_cases h : s ≤ m % p
  · refine .inl ⟨h, by split at he <;> omega, ?_⟩
    intro hMm
    have := Nat.mod_le (m-M) p
    rw [hlow hMm] at this
    omega
  · refine .inr ⟨by omega, by split at he <;> omega, ?_⟩
    intro hz hl
    have hd : p ∣ m-M := Nat.dvd_iff_mod_eq_zero.mpr ((hlow (Nat.le_of_lt hl)).trans hz)
    have := Nat.le_of_dvd (by omega : 0 < m-M) hd
    omega

private theorem reflection (hp : 0 < p) (hd : p ∣ d+1) (q : Nat) :
    ((d*q) % p = 0 ∧ q % p = 0) ∨ (d*q) % p + q % p = p := by
  have hpq : p ∣ d*q + q := by
    rw [← Nat.succ_mul]
    exact Nat.dvd_mul_right_of_dvd hd _
  have he := Nat.mod_eq_zero_of_dvd hpq
  rw [Nat.add_mod_eq_sub] at he
  have := Nat.mod_lt (d*q) hp
  have := Nat.mod_lt q hp
  split at he <;> omega

private theorem small_quotient (hδ : δ ≤ d) (h : d*q < p*δ) :
    q < p := by
  have h' := Nat.mul_le_mul_left p hδ
  rw [Nat.mul_comm p d] at h'
  exact Nat.lt_of_mul_lt_mul_left (by omega : d*q < d*p)

/-! ## Divisors congruent to minus one -/

/-- Initial and final zero sets for `u < v ≤ 2u`. -/
def band (u p M : Nat) : Nat → Prop :=
  phases p M (fun r => r < u) (fun r => 1 ≤ r ∧ r ≤ u)

private theorem band_sub (hu : 0 < u) (hv : u < v) (hb : v ≤ 2*u)
    (hp : p = u+v) (hl : p < M) (hM : M % p = 0) :
    SubPattern u v M (band u p M) (fun x => ¬band u p M x) := by
  intro m
  have hmu := sub_cases (show u < p by omega) hM m
  have hmv := sub_cases (show v < p by omega) hM m
  have hm := Nat.mod_lt m (by omega : 0 < p)
  have he := Nat.mod_le m p
  simp only [band, phases]
  constructor
  · intro hz
    constructor
    · intro h
      have := hmu h
      omega
    · intro h
      have := hmv h
      omega
  · intro hn
    by_cases h : m = M
    · exact .inl h
    by_cases hzero : m % p = 0
    · have h := hmv (by omega)
      omega
    by_cases hmv' : m % p < v
    · have h := hmu (by omega)
      omega
    · have h := hmv (by omega)
      omega

/-- Initial and final zero sets for `u=1` and even `v`. -/
def evens (v p M : Nat) : Nat → Prop :=
  phases p M (fun r => r < v ∧ r % 2 = 0) (fun r => 0 < r ∧ r % 2 = 0)

private theorem evens_sub (hv : 2 < v) (heven : v % 2 = 0)
    (hp : p = 1+v) (hl : p < M) (hM : M % p = 0) :
    SubPattern 1 v M (evens v p M) (fun x => ¬evens v p M x) := by
  intro m
  have hmu := sub_cases (show 1 < p by omega) hM m
  have hmv := sub_cases (show v < p by omega) hM m
  have hm := Nat.mod_lt m (by omega : 0 < p)
  have he := Nat.mod_le m p
  simp only [evens, phases]
  constructor
  · intro hz
    constructor
    · intro h
      have := hmu h
      omega
    · intro h
      have := hmv h
      omega
  · intro hn
    by_cases h : m = M
    · exact .inl h
    by_cases hzero : m % p = 0
    · have h := hmu (by omega)
      omega
    by_cases h1 : m % p = 1 ∧ M ≤ m
    · have h := hmv (by omega)
      omega
    by_cases ht : m % p = v ∧ m < M
    · have h := hmv (by omega)
      omega
    · have h := hmu (by omega)
      omega

/-- A general certificate for reflection by the divisors. The only
possible overlap of the claimed zero classes and their negatives is
residue zero. Before the transition, no positive multiple of the period
can be reached by division from a smaller heap than the transition. -/
theorem reflected (hu : 0 < u) (hv : u < v) (hp : p = u+v)
    (hD : D ≠ []) (hd : ∀ d ∈ D, 1 < d ∧ p ∣ d+1)
    (hM : M = p * D.min hD) (hpz : Z p)
    (hsub : SubPattern u v M Z (fun x => ¬Z x))
    (hzero : ∀ x, Z x → x % p = 0 → x < M)
    (hneg : ∀ x y, Z x → Z y → x % p + y % p ≠ p) :
    (∀ m, value u v D m = 0 ↔ Z m) ∧ ∀ c, ¬ PaperBound u v D c := by
  have hp' : 0 < p := by omega
  have hdv (b : Nat) (hb : b ∈ D) (y : Nat) (hy : 0 < y) (hz : Z (b*y)) :
      ¬Z y := by
    intro hyz
    rcases reflection hp' (hd b hb).2 y with ⟨hh, hh'⟩ | hh
    · have hs := hzero _ hz hh
      rw [hM] at hs
      have hl := small_quotient (List.min_le_of_mem hb) hs
      rw [Nat.mod_eq_of_lt hl] at hh'
      omega
    · exact hneg _ _ hz hyz hh
  have hcert := certify_pattern hu hv hp (List.min_mem hD)
    (hd _ (List.min_mem hD)).1 hM hpz hsub hdv
  have hn (m : Nat) (hm : M ≤ m) (hr : m % p = 0) : value u v D m ≠ 0 :=
    (hcert m).2 (fun hz => Nat.not_lt_of_le hm (hzero m hz hr))
  constructor
  · intro m
    exact ⟨fun h => Classical.byContradiction (fun hz => (hcert m).2 hz h), (hcert m).1⟩
  · apply no_bound_of_class hu hv hp hD hp' M hn
    intro b hb y hy he
    rcases reflection hp' (hd b hb).2 y with ⟨_, h⟩ | h
    · exact hn y hy h
    · have := Nat.mod_lt y hp'
      omega

private theorem transition_gt (hp : 0 < p) (hD : D ≠ [])
    (hd : ∀ d ∈ D, 1 < d) : p < p * D.min hD := by
  simpa using Nat.mul_lt_mul_of_pos_left (hd _ (List.min_mem hD)) hp

/-- For two close subtraction steps and any nonempty list of divisors
congruent to −1 modulo their sum, the zero classes shift from
`0,…,u-1` to `1,…,u` at the first possible division to the heap `u+v`.
This is an exact outcome formula as well as a non-convergence result. -/
theorem reflected_band (hu : 0 < u) (hv : u < v) (hb : v ≤ 2*u)
    (hD : D ≠ []) (hd : ∀ d ∈ D, 1 < d ∧ u+v ∣ d+1) :
    (∀ m, value u v D m = 0 ↔ band u (u+v) ((u+v) * D.min hD) m) ∧
    ∀ c, ¬ PaperBound u v D c := by
  have hl := transition_gt (by omega : 0 < u+v) hD (fun d h => (hd d h).1)
  apply reflected hu hv rfl hD hd rfl
  · exact .inl ⟨hl, by rw [Nat.mod_self]; exact hu⟩
  · exact band_sub hu hv hb rfl hl (Nat.mul_mod_right _ _)
  · intro x hx
    simp only [band, phases] at hx
    omega
  · intro x y hx hy
    simp only [band, phases] at hx hy
    omega

/-- An analogous exact formula when the steps are 1 and an even
number greater than 2. The zero classes change from `0,2,…,v-2` to
`2,4,…,v`. The case `v=2` is covered by `reflected_band`. -/
theorem reflected_evens (hv : 2 < v) (heven : v % 2 = 0)
    (hD : D ≠ []) (hd : ∀ d ∈ D, 1 < d ∧ 1+v ∣ d+1) :
    (∀ m, value 1 v D m = 0 ↔ evens v (1+v) ((1+v) * D.min hD) m) ∧
    ∀ c, ¬ PaperBound 1 v D c := by
  have hl := transition_gt (by omega : 0 < 1+v) hD (fun d h => (hd d h).1)
  apply reflected (by decide : 0 < 1) (by omega : 1 < v) rfl hD hd rfl
  · exact .inl ⟨hl, by rw [Nat.mod_self]; omega⟩
  · exact evens_sub hv heven rfl hl (Nat.mul_mod_right _ _)
  · intro x hx
    simp only [evens, phases] at hx
    omega
  · intro x y hx hy
    simp only [evens, phases] at hx hy
    omega

/-! ## The two subtraction pairs of period five -/

/-- These are the two pairs with sum five. Divisors in the next results
are restricted to particular residue classes. The mixed list `[2,3]`
does not meet those restrictions. -/
def Five (u v : Nat) : Prop := (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)

private theorem Five.steps (h : Five u v) : 0 < u ∧ u < v ∧ 5 = u+v := by
  unfold Five at h
  omega

/-- With divisors in classes 0 and 2, residue `3-u` is always zero.
The two neighbouring classes `2*u-1` and `u+2` are nonzero. -/
private def z02 (u x : Nat) : Prop := x = 0 ∨ x % 5 = 3-u
private def n02 (u x : Nat) : Prop := x % 5 = 2*u-1 ∨ x % 5 = u+2

private theorem sub02 (h : Five u v) : SubPattern u v 0 (z02 u) (n02 u) := by
  intro m
  unfold z02 n02
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem mul02 (h : d % 5 = 0 ∨ d % 5 = 2) (q : Nat) :
    (d*q) % 5 = 0 ∨ (d*q) % 5 = (2*q) % 5 := by
  rw [← Nat.mod_mul_mod d q 5]
  rcases h with h | h <;> simp [h]

/-- The two step pairs of sum five never synchronize when all legal
divisors are congruent to 0 or 2 modulo five. -/
theorem no_bound_five_02 (h : Five u v) (hD : D ≠ [])
    (hd : ∀ d ∈ D, 1 < d ∧ (d % 5 = 0 ∨ d % 5 = 2)) (c : Nat) :
    ¬ PaperBound u v D c := by
  obtain ⟨hu, hv, hp⟩ := h.steps
  have hh (b : Nat) (hb : b ∈ D) (y : Nat) (hy : 0 < y) (hz : z02 u (b*y)) :
      n02 u y := by
    have hm := mul02 (hd _ hb).2 y
    have hbig := (hd _ hb).1
    have hpos := Nat.mul_pos (by omega : 0 < b) hy
    unfold Five at h
    unfold z02 at hz
    unfold n02
    omega
  have hc := certify_steps hu hv (by intro he; unfold n02 at he; unfold Five at h; omega)
    (sub02 h) hh
  apply no_bound_of_class hu hv hp hD (show 2*u-1 < 5 by unfold Five at h; omega) 0
  · exact fun x _ hx => (hc x).2 (.inl hx)
  · intro b hb y _ he
    apply (hc y).2
    have hm := mul02 (hd _ hb).2 y
    unfold n02
    unfold Five at h
    omega

/-- With all divisors in class 3, the first forced change at `M` leads
to a new permanent zero class `2*(3-u)` at `M + 2*(3-u)`. -/
private def z3 (u M x : Nat) : Prop :=
  (x < M + 2*(3-u) ∧ x ≠ M ∧ (x % 5 = 0 ∨ x % 5 = 3-u)) ∨
  (M + 2*(3-u) ≤ x ∧ x % 5 = 2*(3-u))

private def n3 (u M x : Nat) : Prop :=
  x = M ∨ (x < M + 2*(3-u) ∧ x % 5 ≠ 0 ∧ x % 5 ≠ 3-u) ∨
  (M + 2*(3-u) ≤ x ∧ (x % 5 = 0 ∨ x % 5 = u+2))

private theorem sub3 (h : Five u v) (hM : M % 5 = 0) (hl : 5 < M) :
    SubPattern u v M (z3 u M) (n3 u M) := by
  intro m
  unfold z3 n3
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    constructor <;> intro he <;> omega

private theorem mul3 (h : Five u v) (hd : d % 5 = 3) (hδ : δ ≤ d) (hq : 0 < q)
    (hz : z3 u (5*δ) (d*q)) : n3 u (5*δ) q := by
  have hm : (d*q) % 5 = (3*q) % 5 := by rw [← Nat.mod_mul_mod d q 5, hd]
  have hbig : 1 < d := by omega
  have hl : q < d*q := by simpa using Nat.mul_lt_mul_of_pos_right hbig hq
  have hs : d*q < 5*δ → q < 5 := small_quotient hδ
  unfold z3 at hz
  unfold n3
  unfold Five at h
  omega

/-- A second infinite family with the same two subtraction pairs.
Only one eventual zero class and two eventual nonzero classes are used.
The remaining two classes need no periodicity hypothesis. -/
theorem no_bound_five_3 (h : Five u v) (hD : D ≠ [])
    (hd : ∀ d ∈ D, d % 5 = 3) (c : Nat) : ¬ PaperBound u v D c := by
  obtain ⟨hu, hv, hp⟩ := h.steps
  have hbig (b : Nat) (hb : b ∈ D) : 1 < b := by have := hd b hb; omega
  let T := 5 * D.min hD
  have hl : 5 < T := transition_gt (by decide : 0 < 5) hD hbig
  have ht : T % 5 = 0 := Nat.mul_mod_right _ _
  have hpz : z3 u T 5 := by unfold z3; omega
  have hc := certify_pattern hu hv hp (List.min_mem hD) (hbig _ (List.min_mem hD))
    rfl hpz (sub3 h ht hl) (fun b hb _ => mul3 h (hd b hb) (List.min_le_of_mem hb))
  have hn (x : Nat) (hx : T + 2*(3-u) ≤ x) (hr : x % 5 = 0) : value u v D x ≠ 0 :=
    (hc x).2 (.inr (.inr ⟨hx, .inl hr⟩))
  apply no_bound_of_class hu hv hp hD (by decide : 0 < 5) _ hn
  intro b hb y hy he
  rw [← Nat.mod_mul_mod b y 5, hd b hb] at he
  exact hn y hy (by omega)

/-! ## Two progressions contradict a legal subtraction -/

/-- Free division inputs on two progressions separated by a legal
subtraction force two incompatible true zeros if `c` is a bound.
Only the first `c` points after the seeds are needed. -/
theorem no_bound_of_two_gaps (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hoff : ∀ j, 0 < j → j ≤ c → 0 ∉ divValues u v D (a + j * (u+v)))
    (hoff' : ∀ j, 0 < j → j ≤ c → 0 ∉ divValues u v D (a+u + j * (u+v))) :
    ¬ PaperBound u v D c := by
  intro h
  have hp := Nat.mul_le_mul_left c (show 1 ≤ u+v by omega)
  have hz := (h.tail hu hv (true_legal hu hv D a) (pulse_legal hu hv ha D)
    (m := a + c * (u+v)) (by omega)).trans (pulse_zero hu hv hoff)
  have hz' := (h.tail hu hv (true_legal hu hv D (a+u))
    (pulse_legal hu hv (show v ≤ a+u by omega) D)
    (m := a+u + c * (u+v)) (by omega)).trans (pulse_zero hu hv hoff')
  rw [(true_legal hu hv D 0).1 _ (by omega), mex_eq_zero_iff] at hz'
  apply hz'
  exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl
    (by rw [show a+u+c*(u+v)-u = a+c*(u+v) by omega, hz]))))

/-- Find two residues separated by `u` with gcds dividing two. Repeatedly
strip the common factor with `u` from the modulus. The remaining factor
`k` can then be added to both `u` and `2u`. -/
private theorem choose_pair (u : Nat) (hp : 0 < p) :
    ∃ k, Nat.gcd u k = 1 ∧ Nat.gcd p (u+k) = 1 ∧ Nat.gcd p (u+k+u) ∣ 2 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : Nat.gcd p u = 1
    · refine ⟨p, by rwa [Nat.gcd_comm], by simpa using h, ?_⟩
      rw [show u+p+u = u*2 + p by omega, Nat.gcd_add_self_right,
        Nat.gcd_mul_right_right_of_gcd_eq_one h]
      exact Nat.gcd_dvd_right _ _
    let g := Nat.gcd p u
    have hg : 1 < g := by
      have := Nat.gcd_pos_of_pos_left u hp
      unfold g
      omega
    have hgp : g ∣ p := Nat.gcd_dvd_left _ _
    have hgu : g ∣ u := Nat.gcd_dvd_right _ _
    obtain ⟨k, hk, h1, h2⟩ := ih (p/g) (Nat.div_lt_self hp hg)
      (Nat.div_pos (Nat.le_of_dvd hp hgp) (by omega))
    have hk' : Nat.gcd g k = 1 := Nat.eq_one_of_dvd_one
      (hk ▸ Nat.gcd_dvd_gcd_of_dvd_left k hgu)
    have h1' : Nat.gcd g (u+k) = 1 := by rw [Nat.gcd_add_left_right_of_dvd _ hgu, hk']
    have h2' : Nat.gcd g (u+k+u) = 1 := by rw [Nat.gcd_add_right_right_of_dvd _ hgu, h1']
    refine ⟨k, hk, ?_, ?_⟩
    · calc
        _ = Nat.gcd (g*(p/g)) (u+k) := by rw [Nat.mul_div_cancel' hgp]
        _ = 1 := by rw [Nat.gcd_mul_right_left_of_gcd_eq_one h1', h1]
    · have he : Nat.gcd p (u+k+u) = Nat.gcd (p/g) (u+k+u) := by
        calc
          _ = Nat.gcd (g*(p/g)) (u+k+u) := by rw [Nat.mul_div_cancel' hgp]
          _ = _ := Nat.gcd_mul_right_left_of_gcd_eq_one h2'
      rwa [he]

/-- A general arithmetic obstruction. No common factor of *all* the
divisors is required. For example `p=15`, `D=[3,5]` is covered. -/
theorem no_bound_of_gcd (hu : 0 < u) (hv : u < v)
    (hD : ∀ d ∈ D, ¬Nat.gcd (u+v) d ∣ 2) (c : Nat) :
    ¬ PaperBound u v D c := by
  obtain ⟨k, _, h1, h2⟩ := choose_pair u (show 0 < u+v by omega)
  let b := u+k+(u+v)
  have hb : v ≤ b := by unfold b; omega
  have free (x : Nat) (hx : Nat.gcd (u+v) x ∣ 2) (j : Nat) :
      0 ∉ divValues u v D (x+j*(u+v)) := by
    intro h
    obtain ⟨q, hq, _⟩ := List.mem_map.mp h
    obtain ⟨d, hd, _, _, hdv, _⟩ := mem_divisions.mp hq
    have he := Nat.gcd_dvd_gcd_of_dvd_right (u+v) hdv
    rw [Nat.gcd_add_mul_right_right] at he
    exact hD d hd (Nat.dvd_trans he hx)
  apply no_bound_of_two_gaps hu hv hb
  · exact fun j _ _ => free b (by unfold b; rw [Nat.gcd_add_self_right, h1]; decide) j
  · exact fun j _ _ => free (b+u)
      (by rw [show b+u = u+k+u+(u+v) by unfold b; omega, Nat.gcd_add_self_right]; exact h2) j

end IMark.Residue
