import IMark.Research.Density

/-!
# The odd-sum density obstruction above five

For two subtractions `0 < u < v` with odd sum `p = 2h+1`, the subtraction
edges alone allow at most `h` zeros per `p` heaps. For `p ≥ 7` and exact
divisors 2 and 3, a long stretch of windows attaining that bound is
impossible. The obstruction is a triple of even zeros whose halves
would violate the recurrence at a heap coprime to 6.
-/

namespace IMark.Long.Density

open Tracks

variable {u v p h x A N t b : Nat} {f g : Nat → Nat}

private theorem total_end (f : Nat → Nat) (A N : Nat) :
    total f A (N+1) = total f A N + f (A+N) := by
  rw [total_add, total, total, Nat.add_zero]

private theorem total_plus (f g : Nat → Nat) (A N : Nat) :
    total (fun x => f x + g x) A N = total f A N + total g A N := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    rw [total, total, total, ih]
    omega

private theorem total_shift (f : Nat → Nat) (A N t : Nat) :
    total (fun x => f (x+t)) A N = total f (A+t) N := by
  induction N generalizing A with
  | zero => rfl
  | succ N ih =>
    rw [total, total, ih, show A+1+t = A+t+1 by omega]

private theorem total_cap (hc : ∀ x, A ≤ x → x < A+N → f x ≤ b) :
    total f A N ≤ N*b := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    have := hc A (by omega) (by omega)
    have := ih (A := A+1) fun x hl hr => hc x (by omega) (by omega)
    rw [total, Nat.succ_mul]
    omega

private theorem total_comm (f : Nat → Nat) (A N p : Nat) :
    total (fun x => total f x p) A N = total (fun x => total f x N) A p := by
  induction p generalizing A with
  | zero =>
    have h₀ := total_cap (A := A) (N := N) (b := 0) (f := fun x => total f x 0)
      (fun _ _ _ => Nat.le_refl _)
    simpa [total] using h₀
  | succ p ih =>
    change total (fun x => f x + total f (x+1) p) A N = _
    rw [total_plus, total_shift (fun x => total f x p), ih, total]

private theorem two_windows (he : ∀ x, f x + f (x+t) ≤ 1) (A N : Nat) :
    total f A N + total f (A+t) N ≤ N := by
  have ht := total_cap (A := A) (N := N) (b := 1) (f := fun x => f x + f (x+t))
    (fun x _ _ => he x)
  rwa [total_plus, total_shift, Nat.mul_one] at ht

/-- Split one copy of the window after `u` places and one after `v`.
Each part can be paired with a disjoint set of translated indicators. -/
private theorem cycle_cap (eu : ∀ x, f x + f (x+u) ≤ 1)
    (ev : ∀ x, f x + f (x+v) ≤ 1) (A : Nat) :
    2 * total f A (u+v) ≤ u+v := by
  have hu := two_windows eu A v
  have hv := two_windows ev A u
  have h₁ := total_add f A u v
  have h₂ := total_add f A v u
  rw [Nat.add_comm v u] at h₂
  omega

theorem odd_window (hu : 0 < u) (hv : u < v) (hp : u+v = 2*h+1) (A : Nat) :
    count u v A (u+v) ≤ h := by
  have := cycle_cap (fun x => edge hu hv x u (Or.inl rfl))
    (fun x => edge hu hv x v (Or.inr rfl)) A
  unfold count
  omega

private theorem by_threes (f : Nat → Nat) (A N : Nat) :
    total f A (3*N) = total (fun x => f (A+3*x)) 0 N +
      total (fun x => f (A+1+3*x)) 0 N + total (fun x => f (A+2+3*x)) 0 N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.mul_succ, total_add, ih, total_end _ _ N, total_end _ _ N, total_end _ _ N]
    simp only [total, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd,
      show 1+3*N = 3*N+1 by omega, show 2+3*N = 3*N+2 by omega]
    omega

/-- When both subtractions are multiples of three there are three odd
cycles rather than one. The bound already drops by at least one. -/
private theorem three_cycles (hu : 0 < u) (hv : u < v) (hp : u+v = 2*h+1)
    (h₃ : 3 ∣ u) (h₃' : 3 ∣ v) (A : Nat) : count u v A (u+v) < h := by
  obtain ⟨s, hs⟩ := h₃
  obtain ⟨t, ht⟩ := h₃'
  have hj (j : Nat) : total (fun x => mark u v (j+3*x)) 0 (s+t) ≤ (s+t)/2 := by
    have hi := cycle_cap (f := fun x => mark u v (j+3*x)) (u := s) (v := t)
    have eu (x : Nat) : mark u v (j+3*x) + mark u v (j+3*(x+s)) ≤ 1 := by
      rw [show j+3*(x+s) = j+3*x+u by omega]
      exact edge hu hv _ _ (Or.inl rfl)
    have ev (x : Nat) : mark u v (j+3*x) + mark u v (j+3*(x+t)) ≤ 1 := by
      rw [show j+3*(x+t) = j+3*x+v by omega]
      exact edge hu hv _ _ (Or.inr rfl)
    have := hi eu ev 0
    omega
  unfold count
  rw [show u+v = 3*(s+t) by omega, by_threes]
  have := hj A
  have := hj (A+1)
  have := hj (A+2)
  omega

/-! ## The forbidden triple -/

/-- A progression of odd step hits 2 modulo 4 in four terms. If that
term is a multiple of three, four more steps suffice when permitted. -/
private theorem align_even (hp : p = 2*h+1) (hx : ¬ 3 ∣ p ∨ ¬ 3 ∣ x) :
    ∃ j, j ≤ 7 ∧ (x+j*p) % 4 = 2 ∧ ¬ 3 ∣ x+j*p := by
  have he : ∃ j, j ≤ 3 ∧ (x+j*p) % 4 = 2 := by
    have hc : x%4 = 2 ∨ (x+p)%4 = 2 ∨ (x+2*p)%4 = 2 ∨ (x+3*p)%4 = 2 := by omega
    rcases hc with h₀ | h₁ | h₂ | h₃
    · exact ⟨0, by decide, by simpa using h₀⟩
    · exact ⟨1, by decide, by simpa using h₁⟩
    · exact ⟨2, by decide, h₂⟩
    · exact ⟨3, by decide, h₃⟩
  obtain ⟨j, hj, hj'⟩ := he
  by_cases hd : 3 ∣ x+j*p
  · have h₃ : ¬ 3 ∣ p := by
      intro ht
      have : 3 ∣ j*p := Nat.dvd_mul_left_of_dvd ht j
      omega
    exact ⟨j+4, by omega, by rw [Nat.add_mul]; omega, by rw [Nat.add_mul]; omega⟩
  exact ⟨j, by omega, hj', hd⟩

private theorem forbidden_even (hu : 0 < u) (hv : u < v)
    (hx : 2*v < x) (he : x%4 = 2) (h₃ : ¬ 3 ∣ x)
    (h₁ : mark u v (x-2*u) = 1) (h₂ : mark u v x = 1)
    (h₄ : mark u v (x-2*v) = 1) : False := by
  have hq (a : Nat) (ha : a ≤ v) (hz : mark u v (x-2*a) = 1) :
      value u v (x/2-a) ≠ 0 := by
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega)
    rw [show 2*(x/2-a) = x-2*a by omega]
    exact mark_iff.mp hz
  have h₀ : value u v (x/2) ≠ 0 := by
    simpa using hq 0 (by omega) (by simpa using h₂)
  have := gate_dvd (gate_of_ne hu hv (by omega) h₀ (hq v (by omega) h₄) (hq u (by omega) h₁))
  omega

private def Saturated (u v A p h : Nat) : Prop :=
  ∀ x, A ≤ x → x < A+12*p → count u v x p = h

private theorem Saturated.shift (hs : Saturated u v A p h) (hl : A ≤ x)
    (hr : x+t*p < A+12*p) : mark u v (x+t*p) = mark u v x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hr ⊢
    have hp : 0 < p := by omega
    have h₀ := hs (x+t*p) (by omega) (by omega)
    have h₁ := hs (x+t*p+1) (by omega) (by omega)
    unfold count at h₀ h₁
    have := slide (mark u v) (x+t*p) p
    have := ih (by omega)
    omega

private theorem Saturated.no_triple (hs : Saturated u v A p h) (hu : 0 < u) (hv : u < v)
    (he : u+v = p) (hp : p = 2*h+1) (hl : A ≤ x) (hr : x < A+2*p)
    (hd : ¬ 3 ∣ p ∨ ¬ 3 ∣ x+2*u) :
    ¬ (mark u v x = 1 ∧ mark u v (x+2*u) = 1 ∧ mark u v (x+4*u) = 1) := by
  rintro ⟨h₀, h₂, h₄⟩
  obtain ⟨j, hj, heven, h₃⟩ := align_even (x := x+2*u+2*p) hp (by omega)
  have hj' := Nat.mul_le_mul_right p hj
  apply forbidden_even hu hv (by omega) heven h₃
  · rw [show x+2*u+2*p+j*p-2*u = x+(j+2)*p by rw [Nat.add_mul]; omega]
    rw [hs.shift hl (by rw [Nat.add_mul]; omega)]
    exact h₀
  · rw [show x+2*u+2*p+j*p = x+2*u+(j+2)*p by rw [Nat.add_mul]; omega]
    rw [hs.shift (by omega) (by rw [Nat.add_mul]; omega)]
    exact h₂
  · rw [show x+2*u+2*p+j*p-2*v = x+4*u+j*p by omega]
    rw [hs.shift (by omega) (by omega)]
    exact h₄

private theorem Saturated.five (hs : Saturated u v A p h) (hu : 0 < u) (hv : u < v)
    (he : u+v = p) (hp : p = 2*h+1) (hd : ¬ 3 ∣ p) : 5*h ≤ 2*p := by
  let f := mark u v
  have hb (x : Nat) (hl : A ≤ x) (hr : x < A+p) :
      f x + f (x+u) + f (x+2*u) + f (x+3*u) + f (x+4*u) ≤ 2 := by
    have e (t : Nat) : f t + f (t+u) ≤ 1 := edge hu hv _ _ (Or.inl rfl)
    have h₀ := e x
    have h₁ := e (x+u)
    have h₂ := e (x+2*u)
    have h₃ := e (x+3*u)
    rw [show x+u+u = x+2*u by omega] at h₁
    rw [show x+2*u+u = x+3*u by omega] at h₂
    rw [show x+3*u+u = x+4*u by omega] at h₃
    have ht := hs.no_triple hu hv he hp hl (by omega) (Or.inl hd)
    change ¬ (f x = 1 ∧ f (x+2*u) = 1 ∧ f (x+4*u) = 1) at ht
    omega
  have hn := total_cap (f := fun x => f x + f (x+u) + f (x+2*u) + f (x+3*u) +
    f (x+4*u)) (A := A) (N := p) hb
  simp only [total_plus, total_shift] at hn
  have ht (x : Nat) (hl : A ≤ x) (hr : x < A+12*p) : total f x p = h := hs x hl hr
  rw [ht A (by omega) (by omega), ht (A+u) (by omega) (by omega),
    ht (A+2*u) (by omega) (by omega), ht (A+3*u) (by omega) (by omega),
    ht (A+4*u) (by omega) (by omega)] at hn
  omega

private theorem Saturated.seven (hs : Saturated u v A p h) (hu : 0 < u) (hv : u < v)
    (he : u+v = p) (hp : p = 2*h+1) (hd : ¬ 3 ∣ u) : 7*h ≤ 3*p := by
  let f := mark u v
  have hb (x : Nat) (hl : A ≤ x) (hr : x < A+p) :
      f x + f (x+u) + f (x+2*u) + f (x+3*u) + f (x+4*u) +
        f (x+5*u) + f (x+6*u) ≤ 3 := by
    have e (t : Nat) : f t + f (t+u) ≤ 1 := edge hu hv _ _ (Or.inl rfl)
    have h₀ := e x
    have h₁ := e (x+u)
    have h₂ := e (x+2*u)
    have h₃ := e (x+3*u)
    have h₄ := e (x+4*u)
    have h₅ := e (x+5*u)
    rw [show x+u+u = x+2*u by omega] at h₁
    rw [show x+2*u+u = x+3*u by omega] at h₂
    rw [show x+3*u+u = x+4*u by omega] at h₃
    rw [show x+4*u+u = x+5*u by omega] at h₄
    rw [show x+5*u+u = x+6*u by omega] at h₅
    by_cases h₆ : 3 ∣ x+2*u
    · have ht := hs.no_triple hu hv he hp (x := x+2*u) (by omega) (by omega) (by omega)
      rw [show x+2*u+2*u = x+4*u by omega, show x+2*u+4*u = x+6*u by omega] at ht
      change ¬ (f (x+2*u) = 1 ∧ f (x+4*u) = 1 ∧ f (x+6*u) = 1) at ht
      omega
    have ht := hs.no_triple hu hv he hp hl (by omega) (Or.inr h₆)
    change ¬ (f x = 1 ∧ f (x+2*u) = 1 ∧ f (x+4*u) = 1) at ht
    omega
  have hn := total_cap (f := fun x => f x + f (x+u) + f (x+2*u) + f (x+3*u) +
    f (x+4*u) + f (x+5*u) + f (x+6*u)) (A := A) (N := p) hb
  simp only [total_plus, total_shift] at hn
  have ht (x : Nat) (hl : A ≤ x) (hr : x < A+12*p) : total f x p = h := hs x hl hr
  rw [ht A (by omega) (by omega), ht (A+u) (by omega) (by omega),
    ht (A+2*u) (by omega) (by omega), ht (A+3*u) (by omega) (by omega),
    ht (A+4*u) (by omega) (by omega), ht (A+5*u) (by omega) (by omega),
    ht (A+6*u) (by omega) (by omega)] at hn
  omega

/-- Above sum five there is always a deficient window within `12p`
consecutive starts. There is no coprimality assumption on the steps. -/
theorem deficient (hu : 0 < u) (hv : u < v) (he : u+v = p)
    (hp : p = 2*h+1) (hh : 3 ≤ h) (A : Nat) :
    ∃ x, A ≤ x ∧ x < A+12*p ∧ count u v x p < h := by
  apply Classical.byContradiction
  intro hn
  have hs : Saturated u v A p h := by
    intro x hl hr
    have hw := odd_window hu hv (he.trans hp) x
    rw [he] at hw
    exact Nat.le_antisymm hw (Nat.le_of_not_lt fun hx => hn ⟨x, hl, hr, hx⟩)
  by_cases hd : 3 ∣ p
  · by_cases hd' : 3 ∣ u
    · have ht := three_cycles hu hv (he.trans hp) hd' (by omega) A
      rw [he, hs A (by omega) (by omega)] at ht
      omega
    have := hs.seven hu hv he hp hd'
    omega
  have := hs.five hu hv he hp hd
  omega

/-! ## Summing the deficit over an arbitrary interval -/

private theorem total_equal (hc : ∀ x, f x ≤ b) (he : total f A N = N*b) :
    ∀ x, A ≤ x → x < A+N → f x = b := by
  induction N generalizing A with
  | zero => intro x hl hr; omega
  | succ N ih =>
    rw [total, Nat.succ_mul] at he
    have := hc A
    have := total_cap (f := f) (A := A+1) (N := N) (b := b) (fun x _ _ => hc x)
    intro x hl hr
    by_cases hx : x = A
    · subst x
      omega
    exact ih (A := A+1) (by omega) x (by omega) (by omega)

private theorem total_deficit {L : Nat} (hc : ∀ x, f x ≤ b)
    (hd : ∀ a, ∃ x, a ≤ x ∧ x < a+L ∧ f x < b) (A N : Nat) :
    total f A N + N/L ≤ N*b := by
  have hblock (a : Nat) : total f a L + 1 ≤ L*b := by
    have := total_cap (f := f) (A := a) (N := L) (b := b) (fun x _ _ => hc x)
    by_cases he : total f a L = L*b
    · obtain ⟨x, hl, hr, hd'⟩ := hd a
      exact False.elim (Nat.ne_of_lt hd' (total_equal hc he x hl hr))
    omega
  have hmul (t : Nat) : total f A (L*t) + t ≤ (L*t)*b := by
    induction t with
    | zero => simp [total]
    | succ t ih =>
      rw [Nat.mul_succ, total_add, Nat.add_mul]
      have := hblock (A+L*t)
      omega
  have ht := total_add f A (L*(N/L)) (N%L)
  have he := congrArg (fun t => t*b) (Nat.div_add_mod N L)
  change (L*(N/L) + N%L)*b = N*b at he
  rw [Nat.add_mul] at he
  rw [Nat.div_add_mod N L] at ht
  have := hmul (N/L)
  have := total_cap (f := f) (A := A+L*(N/L)) (N := N%L) (b := b)
    (fun x _ _ => hc x)
  omega

private theorem total_floor (hl : ∀ x, A ≤ x → x < A+p → t ≤ f x + b) :
    p*t ≤ total f A p + p*b := by
  induction p generalizing A with
  | zero => simp
  | succ p ih =>
    rw [total, Nat.succ_mul, Nat.succ_mul]
    have := hl A (by omega) (by omega)
    have := ih (A := A+1) fun x lo hi => hl x (by omega) (by omega)
    omega

private theorem total_mono (f : Nat → Nat) (A : Nat) (ht : t ≤ N) :
    total f A t ≤ total f A N := by
  have := total_add f A t (N-t)
  rw [Nat.add_sub_of_le ht] at this
  omega

/-- A quantitative strict gap from the subtraction-only density `h/p`.
In particular the upper Banach density is at most `h/p - 1/(12p²)`. -/
theorem odd_density_gap (hu : 0 < u) (hv : u < v) (he : u+v = p)
    (hp : p = 2*h+1) (hh : 3 ≤ h) (A N : Nat) :
    p * count u v A N + N/(12*p) ≤ h*N + p*h := by
  have hc (x : Nat) : count u v x p ≤ h := by
    rw [← he]
    exact odd_window hu hv (he.trans hp) x
  have hd := total_deficit (f := fun x => count u v x p) hc
    (deficient hu hv he hp hh) A N
  unfold count at hc hd ⊢
  rw [total_comm, Nat.mul_comm N h] at hd
  have hfloor : p * total (mark u v) A N ≤
      total (fun x => total (mark u v) x N) A p + p*h := by
    apply total_floor
    intro x hl hr
    have ht := total_add (mark u v) A (x-A) N
    rw [Nat.add_sub_of_le hl] at ht
    have := total_mono (mark u v) A (t := N) (N := x-A+N) (by omega)
    have := total_mono (mark u v) A (t := x-A) (N := p) (by omega)
    have := hc A
    omega
  omega

end IMark.Long.Density
