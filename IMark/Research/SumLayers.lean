import IMark.Research.SumSix

/-!
# A strict increase of at least two powers of three in the step sum

With exact division by two and three, let the positive subtractions
be 3^a U and 3^a V, where U < V and U is prime to three. If U+V
is divisible by 18 then no uniform settling time exists.

Under a putative bound, odd heaps of exact three-adic order j must
eventually be losing precisely for even j, as long as the step sum
is divisible by 2*3^(j+1). For even a the obstruction lies over
6 modulo 18. For odd a the single choice 4U modulo 18 controls both
division options and the subtraction of 3^a U at the same time.
-/

namespace IMark.Long.SumLayers

open Tracks

variable {u v c a U V m n s k b : Nat}

private theorem positive (a : Nat) : 0 < 3^a := Nat.pow_pos (by decide)

private theorem odd (a : Nat) (hn : ¬ 2 ∣ n) : ¬ 2 ∣ 3^a*n := by
  have h : 3^a%2 = 1 := by
    induction a with
    | zero => decide
    | succ a ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,h,Nat.one_mul,Nat.mod_mod]
  omega

private theorem div_right (h : b ∣ n) (s : Nat) : s*n/b = s*(n/b) := by
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨q,rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < b),Nat.mul_left_comm s,
    Nat.mul_div_cancel_left _ (by omega : 0 < b)]

private theorem scale_sub (h : b ≤ n) (s : Nat) : s*(n-b)+s*b = s*n := by
  rw [← Nat.mul_add,Nat.sub_add_cancel h]

/-- The test is on the actual game with steps u,v. The coordinates
inside the argument of the track are measured in units of s. -/
private theorem unblocked (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hs : 0 < s) (step : u+v = s*k) (start : v ≤ n)
    (clear : ∀ j, 0 ∉ divValues u v (s*(n+j*k))) :
    value u v (s*(n+c*k)) = 0 := by
  have eq (j) : s*n+j*(u+v) = s*(n+j*k) := by rw [step,Nat.mul_add s,Nat.mul_left_comm j]
  apply Classical.byContradiction
  intro no
  have limit := track_bound hu hv hc (n := s*n) (k := c)
    (Nat.le_trans start (Nat.le_trans (Nat.le_mul_of_pos_left _ hs) (Nat.le_succ _)))
    (fun j _ _ => by rw [eq]; exact clear j) (by rwa [eq])
  have : c ≤ c*(u+v) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The eventual phase on odd heaps. The subtractions themselves
need not be divisible by three in this assertion. -/
theorem layer (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (a : Nat) (sum : 6*3^a ∣ u+v) :
    ∃ N, ∀ n, N ≤ n → ¬ 2 ∣ n → ¬ 3 ∣ n →
      (value u v (3^a*n) = 0 ↔ 2 ∣ a) := by
  induction a with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at sum
    refine ⟨SumSix.cutoff u v c,?_⟩
    intro n large oddN unit
    rw [Nat.pow_zero,Nat.one_mul]
    exact iff_of_true (SumSix.coprime_zero hu hv sum hc large oddN unit) (by decide)
  | succ a ih =>
    have down : 6*3^a ∣ u+v := by
      apply Nat.dvd_trans _ sum
      rw [Nat.pow_succ,← Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    obtain ⟨N,prior⟩ := ih down
    obtain ⟨t,eq⟩ := sum
    have step : u+v = 3^(a+1)*(6*t) := by rw [eq]; ac_rfl
    let k := 6*t
    refine ⟨N+v+c*k,?_⟩
    intro n big parity unit
    by_cases even : 2 ∣ a
    · have hit := (prior n (by omega) parity unit).mpr even
      have absent : value u v (3^(a+1)*n) ≠ 0 := by
        rw [Nat.pow_succ',Nat.mul_assoc]
        intro bad
        exact quotient_ne (.inr rfl) (Nat.mul_pos (positive _) (by omega : 0 < n)) bad hit
      exact iff_of_false absent (by omega)
    let p := n-c*k
    have start : N+v ≤ p := by unfold p; omega
    have clear (j : Nat) : 0 ∉ divValues u v (3^(a+1)*(p+j*k)) := by
      have dv (i : Nat) : 6 ∣ i*k := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 6 t) i
      have e : p+c*k = n := by unfold p; omega
      have := dv c
      have := dv j
      have oddP : ¬ 2 ∣ p+j*k := by omega
      have unitP : ¬ 3 ∣ p+j*k := by omega
      intro gate
      rcases gate_cases gate with ⟨d,_⟩|⟨_,z⟩
      · exact odd _ oddP d
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at z
      exact even ((prior _ (by omega) oddP unitP).mp z)
    have z := unblocked hu hv hc (positive (a+1)) step (show v ≤ p by omega) clear
    change value u v (3^(a+1)*(p+c*k)) = 0 at z
    rw [show p+c*k = n by unfold p; omega] at z
    exact iff_of_true z (by omega)

private theorem defeats (hu : 0 < u) (hv : u < v) (hc : PaperBound u v c)
    (hs : 0 < s) (step : u+v = s*k) (start : v ≤ n)
    (row : ∀ j, value u v (s*(n+j*k)) ≠ 0 ∧ 0 ∉ divValues u v (s*(n+j*k))) :
    False :=
  (row c).1 (unblocked hu hv hc hs step start (fun j => (row j).2))

/-- When the common exponent is even, every late even input on
that layer has a losing subtraction follower. -/
private theorem even_case (ua : u = 3^a*U) (va : v = 3^a*V)
    (hu : 0 < u) (hv : u < v) (ord : U < V) (sum : 18 ∣ U+V)
    (oddU : ¬ 2 ∣ U) (unit : ¬ 3 ∣ U) (parity : 2 ∣ a)
    (hc : PaperBound u v c) : False := by
  have step : u+v = 3^a*(U+V) := by rw [ua,va,Nat.mul_add]
  have div : 6*3^a ∣ u+v := by
    rw [step,Nat.mul_comm 6]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (by omega)
  obtain ⟨N,prior⟩ := layer hu hv hc a div
  have lose (m) (big : N ≤ m) (o : ¬ 2 ∣ m) (d : ¬ 3 ∣ m) :
      value u v (3^a*m) = 0 := (prior m big o d).mpr parity
  have win (m) (big : N+V ≤ m) (e : 2 ∣ m) : value u v (3^a*m) ≠ 0 := by
    by_cases d : 3 ∣ m-U
    · have z := lose (m-V) (by omega) (by omega) (by omega)
      have w := add_v_ne (by omega : 0 < v) z
      rwa [show 3^a*(m-V)+v = 3^a*m by rw [va]; exact scale_sub (by omega) _] at w
    have z := lose (m-U) (by omega) (by omega) d
    have w := add_u_ne hu z
    rwa [show 3^a*(m-U)+u = 3^a*m by rw [ua]; exact scale_sub (by omega) _] at w
  let n := 18*(N+v+V+1)+6
  apply defeats hu hv hc (positive a) step (show v ≤ n by unfold n; omega)
  intro j
  let m := n+j*(U+V)
  have dv : 18 ∣ j*(U+V) := Nat.dvd_mul_left_of_dvd sum j
  have big : 6*(N+V+1) ≤ m := by unfold m n; omega
  have rem : m%18 = 6 := by unfold m n; omega
  refine ⟨win m (by omega) (by omega),?_⟩
  intro gate
  rcases gate_cases gate with ⟨_,z⟩|⟨_,z⟩
  · change value u v (3^a*m/2) = 0 at z
    rw [div_right (by omega : 2 ∣ m)] at z
    by_cases e : 2 ∣ m/2
    · exact win _ (by omega) e z
    have src := lose (m/6) (by omega) (by omega) (by omega)
    exact quotient_ne (.inr rfl)
      (Nat.mul_pos (positive a) (by omega : 0 < m/6))
      (by rw [Nat.mul_left_comm,show 3*(m/6) = m/2 by omega]; exact z) src
  change value u v (3^a*m/3) = 0 at z
  rw [div_right (by omega : 3 ∣ m)] at z
  exact win _ (by omega) (by omega) z

/-- For odd common exponent use m congruent to 4U modulo 18.
Then m-U is exactly divisible by three once, as is m/2-V when
m/2 is even. The quotient by three uses the preceding even layer. -/
private theorem odd_case (ua : u = 3^(a+1)*U) (va : v = 3^(a+1)*V)
    (hu : 0 < u) (hv : u < v) (ord : U < V) (sum : 18 ∣ U+V)
    (oddU : ¬ 2 ∣ U) (unit : ¬ 3 ∣ U) (even : 2 ∣ a)
    (hc : PaperBound u v c) : False := by
  have step : u+v = 3^(a+1)*(U+V) := by rw [ua,va,Nat.mul_add]
  have high : 6*3^(a+2) ∣ u+v := by
    rw [step,show 6*3^(a+2) = 3^(a+1)*18 by rw [Nat.pow_succ _ (a+1)]; omega]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) sum
  have low : 6*3^a ∣ u+v :=
    Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl 6) (Nat.pow_dvd_pow 3 (by omega))) high
  obtain ⟨A,below⟩ := layer hu hv hc a low
  obtain ⟨B,above⟩ := layer hu hv hc (a+2) high
  have earlier (m) (big : A ≤ m) (o : ¬ 2 ∣ m) (d : ¬ 3 ∣ m) :
      value u v (3^a*m) = 0 := (below m big o d).mpr even
  have later (m) (big : 3*B ≤ m) (o : ¬ 2 ∣ m) (d : 3 ∣ m) (e : ¬ 9 ∣ m) :
      value u v (3^(a+1)*m) = 0 := by
    have z := (above (m/3) (by omega) (by omega) (by omega)).mpr (by omega)
    rwa [Nat.pow_succ _ (a+1),Nat.mul_assoc,Nat.mul_div_cancel' d] at z
  let n := 18*(A+B+v+V+1)+4*U
  apply defeats hu hv hc (positive (a+1)) step (show v ≤ n by unfold n; omega)
  intro j
  let m := n+j*(U+V)
  have dv : 18 ∣ j*(U+V) := Nat.dvd_mul_left_of_dvd sum j
  have big : 6*(A+B+V+1) ≤ m := by unfold m n; omega
  have rem : m%18 = (4*U)%18 := by unfold m n; omega
  have z := later (m-U) (by omega) (by omega) (by omega) (by omega)
  have w := add_u_ne hu z
  rw [show 3^(a+1)*(m-U)+u = 3^(a+1)*m by rw [ua]; exact scale_sub (by omega) _] at w
  refine ⟨w,?_⟩
  intro gate
  rcases gate_cases gate with ⟨_,q⟩|⟨_,q⟩
  · change value u v (3^(a+1)*m/2) = 0 at q
    rw [div_right (by omega : 2 ∣ m)] at q
    by_cases e : 2 ∣ m/2
    · have z' := later (m/2-V) (by omega) (by omega) (by omega) (by omega)
      have no := add_v_ne (by omega : 0 < v) z'
      rw [show 3^(a+1)*(m/2-V)+v = 3^(a+1)*(m/2) by
        rw [va]; exact scale_sub (by omega) _] at no
      exact no q
    have src := earlier (m/2) (by omega) e (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc] at q
    exact quotient_ne (.inr rfl) (Nat.mul_pos (positive a) (by omega : 0 < m/2)) q src
  change value u v (3^(a+1)*m/3) = 0 at q
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at q
  have src := earlier (m-3*U) (by omega) (by omega) (by omega)
  have no := add_u_ne hu src
  rw [show 3^a*(m-3*U)+u = 3^a*m by
    rw [ua,Nat.pow_succ,Nat.mul_assoc]; exact scale_sub (by omega) _] at no
  exact no q

/-- The common power of three is arbitrary. -/
theorem scaled_eighteen (a : Nat) (hu : 0 < U) (hv : U < V)
    (sum : 18 ∣ U+V) (unit : ¬ 3 ∣ U) (c : Nat) :
    ¬ PaperBound (3^a*U) (3^a*V) c := by
  have left := Nat.mul_pos (positive a) hu
  have right := Nat.mul_lt_mul_of_pos_left hv (positive a)
  by_cases e : 2 ∣ U
  · apply SumSix.even_steps left right
    · rw [← Nat.mul_add]
      exact Nat.dvd_mul_left_of_dvd (by omega : 6 ∣ U+V) _
    exact Nat.dvd_mul_left_of_dvd e _
  intro hc
  by_cases h : 2 ∣ a
  · exact even_case rfl rfl left right hv sum e unit h hc
  cases a with
  | zero => omega
  | succ a => exact odd_case rfl rfl left right hv sum e unit (by omega) hc

/-- Direct divisibility form. No normalized step data need be supplied. -/
theorem jump (hu : 0 < u) (hv : u < v)
    (base : 3^a ∣ u) (exact_order : ¬ 3^(a+1) ∣ u) (sum : 18*3^a ∣ u+v)
    (c : Nat) : ¬ PaperBound u v c := by
  have whole := Nat.dvd_trans (Nat.dvd_mul_left (3^a) 18) sum
  have other : 3^a ∣ v := (Nat.dvd_add_right base).mp whole
  obtain ⟨U,rfl⟩ := base
  obtain ⟨V,rfl⟩ := other
  have unit : ¬ 3 ∣ U := by
    intro bad
    exact exact_order (by rw [Nat.pow_succ]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) bad)
  have sum' : 18 ∣ U+V := by
    rw [← Nat.mul_add,Nat.mul_comm 18] at sum
    exact Nat.dvd_of_mul_dvd_mul_left (positive a) sum
  exact scaled_eighteen a (Nat.pos_of_mul_pos_left hu)
    ((Nat.mul_lt_mul_left (positive _)).mp hv) sum' unit c

end IMark.Long.SumLayers
