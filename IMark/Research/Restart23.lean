import IMark.Research.Waves23

/-!
# No restart after a long multiplicative gap in the zero residue

In the (2,3) game a sufficiently large zero heap divisible by five
must have an earlier zero heap divisible by five at a comparable scale.
The key point is to treat the first new zero separately. Its two
subtraction followers cannot both be blocked by the exceptions that
can survive in the preceding interval.
-/

namespace IMark.Long.Restart23

open Tracks OffsetGrid Waves23

variable {x y z n k : Nat}

/-- The relevant part of the preceding interval. The endpoint itself
is excluded from every weight assumption. -/
private structure Band (x : Nat) : Prop where
  large : 20000000 ≤ x
  five : 5 ∣ x
  high : ∀ n, 5 ∣ n → x ≤ 8*n → n < x → 340200 ≤ weight 2 3 n

private def Recent (x y : Nat) : Prop := x ≤ y+400 ∧ y < x ∧ 5 ∣ y

private theorem Band.zone (h : Band x) (hd : 5 ∣ y) (hl : x ≤ 4*y)
    (hr : 4*y ≤ 3*x) : Zone y 340200 := by
  have := h.large
  refine ⟨by omega, ?_⟩
  intro n h₁ h₂ hm
  exact h.high n (by omega) (by omega) (by omega)

private theorem Band.previous (h : Band x) (hr : Recent x y) :
    value 2 3 (y-5) ≠ 0 := by
  have := h.large
  unfold Recent at hr
  have hw := h.high (y-5) (by omega) (by omega) (by omega)
  exact weight_pos.mp (by omega)

private theorem Band.anchor (h : Band x) (hr : Recent x y) (hd : 36 ∣ y) :
    Grid.Aligned 2 3 y (0+2) := by
  have := h.large
  unfold Recent at hr
  have hw := h.high y (by omega) (by omega) (by omega)
  refine ⟨hd, project (by decide) (by decide) rfl hd (t := 0) (n := y) (by simp) ?_⟩
  simp only [budget]
  omega

/-- A rise has a source, and any source prevents persistence for
`s` steps. A nearby multiple of 36 supplies a source if necessary. -/
private theorem source (h : Band x) (Q S : Nat → Prop) (s : Nat) (hs : 1 ≤ s ∧ s ≤ 2)
    (start : ∀ y, Recent x y → Q y → ¬Q (y-5) → S y)
    (stop : ∀ y, Recent x y → S y → ¬Q (y+5*s))
    (anchor : ∀ y, Recent x y → 36 ∣ y → Q y → S y)
    (he : Q (x-5)) : ∃ j, 1 ≤ j ∧ j ≤ s ∧ S (x-5*j) := by
  have hx := h.large
  have hd := h.five
  apply Classical.byContradiction
  intro hb
  have all (j : Nat) (hl : 1 ≤ j) (hj : j ≤ 38) : Q (x-5*j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases h₁ : j = 1
      · simpa [h₁] using he
      let y := x-5*(j-1)
      have hy : Recent x y := by unfold Recent y; omega
      have hq : Q y := ih _ (by omega) (by omega) (by omega)
      rw [show x-5*j = y-5 by unfold y; omega]
      apply Classical.byContradiction
      intro hp
      have hw := start y hy hq hp
      by_cases ht : j-1 ≤ s
      · exact hb ⟨j-1, by omega, ht, hw⟩
      apply stop y hy hw
      rw [show y+5*s = x-5*(j-1-s) by unfold y; omega]
      exact ih _ (by omega) (by omega) (by omega)
  obtain ⟨m, t, _, h₁, h₂, h₃⟩ := OffsetGrid.round (n := x-15) (k := 2) (by omega)
  have hm : Recent x m := by unfold Recent; omega
  have hq : Q m := by
    rw [show m = x-5*(t+3) by omega]
    exact all _ (by omega) (by omega)
  apply stop m hm (anchor m hm h₁ hq)
  rw [show m+5*s = x-5*(t+3-s) by omega]
  exact all _ (by omega) (by omega)

private theorem from_left (h : Band x) (he : L (x-5)) :
    ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ 3 ∣ x-5*j ∧ L ((x-5*j)/3) := by
  have hx := h.large
  refine source h L (fun y => 3 ∣ y ∧ L (y/3)) 2 (by decide) ?_ ?_ ?_ he
  · intro y hr hy hp
    have hm := h.previous hr
    unfold Recent at hr
    have h₃ : value 2 3 (y-3) ≠ 0 := by
      rw [show y-3 = y-1-2 by omega]
      exact sub_u_ne (by decide) (by omega) hy
    have hg := gate_of_ne (by decide) (by decide) (by omega) h₃
      (by rw [show y-3-3 = y-5-1 by omega]; exact hp)
      (by rwa [show y-3-2 = y-5 by omega])
    rcases gate_cases hg with ⟨hd, hz⟩ | ⟨hd, hz⟩
    · have hq := h.zone (y := (y-5)/2) (by omega) (by omega) (by omega)
      have hb : R ((y-5)/2) := by unfold R; rwa [show (y-5)/2+1 = (y-3)/2 by omega]
      apply False.elim
      apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ ((hq.trim (by decide)).afterR hb)
      rwa [show 2*((y-5)/2+2) = y-1 by omega]
    · refine ⟨by omega, ?_⟩
      change value 2 3 (y/3-1) = 0
      rwa [show y/3-1 = (y-3)/3 by omega]
  · rintro y hr ⟨hd, hz⟩ hq
    unfold Recent at hr
    have ha := h.zone (y := y/3) (by omega) (by omega) (by omega)
    apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ ((ha.trim (by decide)).afterL hz)
    rwa [show 3*(y/3+3) = y+5*2-1 by omega]
  · intro y hr hd hy
    exact ⟨by omega, (h.anchor hr hd).third23.mp hy⟩

private theorem from_right (h : Band x) (he : R (x-5)) :
    2 ∣ x-5 ∧ L ((x-5)/2) := by
  have hx := h.large
  suffices ht : ∃ j, 1 ≤ j ∧ j ≤ 1 ∧ 2 ∣ x-5*j ∧ L ((x-5*j)/2) by
    obtain ⟨j, hj, hj', hh⟩ := ht
    simpa [show j = 1 by omega] using hh
  refine source h R (fun y => 2 ∣ y ∧ L (y/2)) 1 (by decide) ?_ ?_ ?_ he
  · intro y hr hy hp
    have hm := h.previous hr
    unfold Recent at hr
    have h₂ : value 2 3 (y-2) ≠ 0 := by
      rw [show y-2 = y+1-3 by omega]
      exact sub_v_ne (by decide) (by omega) hy
    have hg := gate_of_ne (by decide) (by decide) (by omega) h₂
      (by rwa [show y-2-3 = y-5 by omega])
      (by rw [show y-2-2 = y-5+1 by omega]; exact hp)
    rcases gate_cases hg with ⟨hd, hz⟩ | ⟨hd, hz⟩
    · refine ⟨by omega, ?_⟩
      change value 2 3 (y/2-1) = 0
      rwa [show y/2-1 = (y-2)/2 by omega]
    · have hq := h.zone (y := (y-5)/3) (by omega) (by omega) (by omega)
      have hb : R ((y-5)/3) := by unfold R; rwa [show (y-5)/3+1 = (y-2)/3 by omega]
      apply False.elim
      apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ ((hq.trim (by decide)).afterR hb)
      rwa [show 3*((y-5)/3+2) = y+1 by omega]
  · rintro y hr ⟨hd, hz⟩ hq
    unfold Recent at hr
    have ha := h.zone (y := y/2) (by omega) (by omega) (by omega)
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ ((ha.trim (by decide)).afterL hz)
    rwa [show 2*(y/2+3) = y+5*1+1 by omega]
  · intro y hr hd hy
    exact ⟨by omega, (h.anchor hr hd).one23.mp hy⟩

/-! ## The two incompatible sources -/

private structure Centre (y : Nat) : Prop where
  dvd : 81 ∣ y
  bit : L y
  third : L (y/3)
  noHalf : ¬ L (y/2)

private theorem centre (h : Zone y 2000) (he : L y) (hd : 2 ∣ y) (ht : 81 ∣ y) :
    Centre y := by
  refine ⟨ht, he, (even_source h he hd).2, ?_⟩
  have := h.left
  have hs : Zone (y-5) 2 := h.sub (by omega) (by omega) (by omega)
  rcases hs.pair with hz | hz
  · apply False.elim
    apply sub_u_ne (by decide) (by omega) he
    rwa [show y-1-2 = y-5+2 by omega]
  · intro hl
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ hl
    rwa [show 2*(y/2-1) = y-5+3 by omega]

private theorem centreL (h : Zone y 170100) (he : L y) :
    ∃ z, Centre z ∧ (y = z ∨ y = z+5) := by
  have hx := h.left
  have hd : 81 ∣ y ∨ 81 ∣ y-5 := left_residues (k := 4) h he
  by_cases hp : 2 ∣ y
  · have := (even_source (h.trim (by decide)) he hp).1
    exact ⟨y, centre (h.trim (by decide)) he hp (by omega), Or.inl rfl⟩
  · have hn := odd_excluded (h.trim (by decide)) he hp
    rcases originL (h.trim (by decide)) he with ⟨h₃, _⟩ | ⟨hl, _⟩
    · exact False.elim (hn h₃)
    · have ht : Zone (y-5) 2000 := h.sub (by omega) (by omega) (by omega)
      exact ⟨y-5, centre ht hl (by omega) (by omega), Or.inr (by omega)⟩

private theorem centreR (h : Zone y 340200) (he : R y) :
    ∃ z, Centre z ∧ (y = 2*z ∨ y = 2*z+10) := by
  obtain ⟨hd, hl⟩ := originR (h.trim (by decide)) he
  have hq : Zone (y/2) 170100 := h.half (by omega) (by decide)
  obtain ⟨z, hz, _⟩ := centreL hq hl
  exact ⟨z, hz, by omega⟩

/-- If the first subtraction follower is nonzero, a left exception
must occur near the indicated third or quarter of the endpoint. -/
private theorem at_three (h : Band x) (hz : value 2 3 (x-3) ≠ 0) :
    ∃ y, Centre y ∧ ((3*y ≤ x ∧ x ≤ 3*y+35) ∨ (4*y ≤ x ∧ x ≤ 4*y+35)) := by
  have hx := h.large
  have hd := h.five
  by_cases he : L (x-5)
  · obtain ⟨j, hj, hj', h₃, hl⟩ := from_left h he
    have hq := h.zone (y := (x-5*j)/3) (by omega) (by omega) (by omega)
    obtain ⟨y, hy, ht⟩ := centreL (hq.trim (by decide)) hl
    exact ⟨y, hy, Or.inl (by omega)⟩
  have hw := h.high (x-5) (by omega) (by omega) (by omega)
  have hg := gate_of_ne (by decide) (by decide) (by omega) hz
    (by rw [show x-3-3 = x-5-1 by omega]; exact he)
    (by rw [show x-3-2 = x-5 by omega]; exact weight_pos.mp (by omega))
  rcases gate_cases hg with ⟨hd', hp⟩ | ⟨hd', hp⟩
  · have hq := h.zone (y := (x-5)/2) (by omega) (by omega) (by omega)
    have hr : R ((x-5)/2) := by unfold R; rwa [show (x-5)/2+1 = (x-3)/2 by omega]
    obtain ⟨y, hy, ht⟩ := centreR hq hr
    exact ⟨y, hy, Or.inr (by omega)⟩
  · have hq := h.zone (y := x/3) (by omega) (by omega) (by omega)
    have hl : L (x/3) := by
      change value 2 3 (x/3-1) = 0
      rwa [show x/3-1 = (x-3)/3 by omega]
    obtain ⟨y, hy, ht⟩ := centreL (hq.trim (by decide)) hl
    exact ⟨y, hy, Or.inl (by omega)⟩

private theorem at_two (h : Band x) (hz : value 2 3 (x-2) ≠ 0) :
    ∃ z, Centre z ∧ ((2*z ≤ x ∧ x ≤ 2*z+35) ∨ (6*z ≤ x ∧ x ≤ 6*z+35)) := by
  have hx := h.large
  have hd := h.five
  by_cases he : R (x-5)
  · obtain ⟨h₂, hl⟩ := from_right h he
    have hq := h.zone (y := (x-5)/2) (by omega) (by omega) (by omega)
    obtain ⟨z, hz, ht⟩ := centreL (hq.trim (by decide)) hl
    exact ⟨z, hz, Or.inl (by omega)⟩
  have hw := h.high (x-5) (by omega) (by omega) (by omega)
  have hg := gate_of_ne (by decide) (by decide) (by omega) hz
    (by rw [show x-2-3 = x-5 by omega]; exact weight_pos.mp (by omega))
    (by rw [show x-2-2 = x-5+1 by omega]; exact he)
  rcases gate_cases hg with ⟨hd', hp⟩ | ⟨hd', hp⟩
  · have hq := h.zone (y := x/2) (by omega) (by omega) (by omega)
    have hl : L (x/2) := by
      change value 2 3 (x/2-1) = 0
      rwa [show x/2-1 = (x-2)/2 by omega]
    obtain ⟨z, hz, ht⟩ := centreL (hq.trim (by decide)) hl
    exact ⟨z, hz, Or.inl (by omega)⟩
  · have hq := h.zone (y := (x-5)/3) (by omega) (by omega) (by omega)
    have hr : R ((x-5)/3) := by unfold R; rwa [show (x-5)/3+1 = (x-2)/3 by omega]
    obtain ⟨z, hz, ht⟩ := centreR hq hr
    exact ⟨z, hz, Or.inr (by omega)⟩

private theorem Band.nonzero (h : Band x) : value 2 3 x ≠ 0 := by
  intro hz
  have hx := h.large
  obtain ⟨y, hy, h₃⟩ := at_three h (sub_v_ne (by decide) (by omega) hz)
  obtain ⟨z, hz, h₂⟩ := at_two h (sub_u_ne (by decide) (by omega) hz)
  have h81 := hy.dvd
  have h81' := hz.dvd
  rcases h₃ with h₃ | h₃ <;> rcases h₂ with h₂ | h₂
  · apply hy.noHalf
    rw [show y/2 = z/3 by omega]
    exact hz.third
  · apply hy.noHalf
    rw [show y/2 = z by omega]
    exact hz.bit
  · apply hz.noHalf
    rw [show z/2 = y by omega]
    exact hy.bit
  · apply hz.noHalf
    rw [show z/2 = y/3 by omega]
    exact hy.third

/-! ## A previous zero at a comparable scale -/

/-- Any small weight at a multiple of five can be traced to an actual
zero at a multiple of five. The maximum with 3 covers the origin. -/
theorem weight_source (u v n : Nat) (h5 : 5 ∣ n) :
    ∃ m, m ≤ n ∧ 5 ∣ m ∧ value u v m = 0 ∧
      n ≤ (2 * weight u v n + 1) * max m 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : value u v n = 0
    · have hw : ¬0 < weight u v n := fun h => weight_pos.mp h hz
      refine ⟨n, by omega, h5, hz, ?_⟩
      rw [show weight u v n = 0 by omega]
      simp
      exact Nat.le_max_left _ _
    have hn : 0 < n := by
      have := weight_le u v n
      have := weight_pos.mpr hz
      omega
    have hw := weight_eq hz
    rcases Nat.le_total (2 * weight u v (half n) + n%2)
      (3 * weight u v (third n) + (2*n)%3) with h | h
    · rw [Nat.min_eq_left h] at hw
      have hq := half_lt hn
      have hp : 5 ∣ half n := by unfold half; omega
      have hn' : n ≤ 2 * half n + 5*(n%2) := by unfold half; omega
      obtain ⟨m, hm, hd, hz, hs⟩ := ih _ hq hp
      refine ⟨m, by omega, hd, hz, ?_⟩
      rw [show 2 * weight u v n + 1 =
        2 * (2 * weight u v (half n) + 1) + (1 + 2*(n%2)) by omega,
        Nat.add_mul, Nat.mul_assoc]
      have := Nat.mul_le_mul_left (1 + 2*(n%2)) (show 3 ≤ max m 3 by omega)
      omega
    · rw [Nat.min_eq_right h] at hw
      have hq := third_lt hn
      have hp : 5 ∣ third n := by unfold third; omega
      have hn' : n ≤ 3 * third n + 5*((2*n)%3) := by unfold third; omega
      obtain ⟨m, hm, hd, hz, hs⟩ := ih _ hq hp
      refine ⟨m, by omega, hd, hz, ?_⟩
      rw [show 2 * weight u v n + 1 =
        3 * (2 * weight u v (third n) + 1) + 2*((2*n)%3) by omega,
        Nat.add_mul, Nat.mul_assoc]
      have := Nat.mul_le_mul_left (2*((2*n)%3)) (show 3 ≤ max m 3 by omega)
      omega

/-- Every sufficiently large zero in the central residue has an earlier
one in a fixed multiplicative range. No convergence hypothesis is used. -/
theorem predecessor (hx : 20000000 ≤ x) (hd : 5 ∣ x) (hz : value 2 3 x = 0) :
    ∃ m, m < x ∧ 5 ∣ m ∧ value 2 3 m = 0 ∧ x ≤ 5443200 * m := by
  apply Classical.byContradiction
  intro hn
  apply Band.nonzero _ hz
  refine ⟨hx, hd, ?_⟩
  intro n h₅ hl hr
  by_cases hw : 340200 ≤ weight 2 3 n
  · exact hw
  obtain ⟨m, hm, h₁, h₂, h₃⟩ := weight_source 2 3 n h₅
  have := Nat.mul_le_mul_right (max m 3)
    (show 2 * weight 2 3 n + 1 ≤ 680400 by omega)
  exact False.elim (hn ⟨m, by omega, h₁, h₂, by omega⟩)

def Window (N : Nat) : Prop :=
  ∃ m, N ≤ m ∧ m ≤ 5443200*N + 20000000 ∧ 5 ∣ m ∧ value 2 3 m = 0

/-- Once a whole window is empty, the residue never returns. -/
theorem window_of_later {N : Nat} (hn : N ≤ x) (hd : 5 ∣ x) (hz : value 2 3 x = 0) :
    Window N := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases ht : x ≤ 5443200*N + 20000000
    · exact ⟨x, hn, ht, hd, hz⟩
    obtain ⟨m, hm, h₁, h₂, h₃⟩ := predecessor (by omega) hd hz
    exact ih m hm (by omega) h₁ h₂

/-- A finite last zero in this residue alone precludes uniform
convergence. This implication works for either step-five game. -/
theorem no_bound_of_last {u v N : Nat} (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (h : ∀ n, N ≤ n → 5 ∣ n → value u v n ≠ 0) : ¬ ∃ c, PaperBound u v c := by
  apply OffsetGrid.no_bound hu hv h5
  intro b
  let n := 5 * ((2*b+1)*(N+3))
  refine ⟨n, ?_⟩
  obtain ⟨m, _, hd, hz, hs⟩ := weight_source u v n (Nat.dvd_mul_right _ _)
  have hm : m < N := by
    by_cases he : N ≤ m
    · exact False.elim (h m he hd hz)
    · omega
  by_cases he : b < weight u v n
  · exact he
  have hp := Nat.mul_le_mul (show 2 * weight u v n + 1 ≤ 2*b + 1 by omega)
    (show max m 3 ≤ N+3 by omega)
  have ht : 0 < (2*b+1)*(N+3) := Nat.mul_pos (by omega) (by omega)
  have hn : n = 5 * ((2*b+1)*(N+3)) := rfl
  omega

theorem no_bound_of_empty {N : Nat} (h : ¬Window N) : ¬ ∃ c, PaperBound 2 3 c :=
  no_bound_of_last (N := N) (by decide) (by decide) rfl
    (fun _ hn hd hz => h (window_of_later hn hd hz))

end IMark.Long.Restart23
