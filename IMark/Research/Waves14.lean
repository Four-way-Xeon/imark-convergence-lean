import IMark.Research.Waves14Sound

/-!
# Two families of exceptions for subtractions 1 and 4

In a sufficiently high-weight region the two off-pattern zero classes
inherit their exceptions by a single exact division by three. Iteration
restricts the left and right exceptions to two specified congruences.
This gives a region of the ideal period-five pattern whose length is
linear in the initial weight.
-/

namespace IMark.Long.Waves14

open Tracks OffsetGrid

variable {x y r s k : Nat}

/-- A two-sided interval on one residue class, with a lower bound on
all weights in the interval. The radius counts steps of length five. -/
structure Zone (x r : Nat) : Prop where
  left : 5*r < x
  high : ∀ y, x ≤ y + 5*r → y ≤ x + 5*r → y % 5 = x % 5 → r ≤ weight 1 4 y

theorem Zone.sub (h : Zone x r) (hl : x + 5*s ≤ y + 5*r)
    (hr : y + 5*s ≤ x + 5*r) (hm : y%5 = x%5) : Zone y s := by
  have := h.left
  refine ⟨by omega, ?_⟩
  intro z h₁ h₂ h₃
  exact Nat.le_trans (by omega) (h.high z (by omega) (by omega) (h₃.trans hm))

theorem Zone.trim (h : Zone x r) (hs : s ≤ r) : Zone x s :=
  h.sub (by omega) (by omega) rfl

theorem Zone.half (h : Zone x r) (he : 2*y = x) (hs : 2*s ≤ r) : Zone y s := by
  have := h.left
  refine ⟨by omega, ?_⟩
  intro z hl hr hm
  by_cases ht : s = 0
  · omega
  have hw := h.high (2*z) (by omega) (by omega) (by omega)
  have hz := weight_pos.mp (show 0 < weight 1 4 (2*z) by omega)
  rw [weight_eq hz, half_exact (Nat.dvd_mul_right 2 z),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hw
  omega

theorem Zone.third (h : Zone x r) (he : 3*y = x) (hs : 3*s ≤ r) : Zone y s := by
  have := h.left
  refine ⟨by omega, ?_⟩
  intro z hl hr hm
  by_cases ht : s = 0
  · omega
  have hw := h.high (3*z) (by omega) (by omega) (by omega)
  have hz := weight_pos.mp (show 0 < weight 1 4 (3*z) by omega)
  rw [weight_eq hz, third_exact (Nat.dvd_mul_right 3 z),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hw
  omega


def L (x : Nat) : Prop := value 1 4 (x-2) = 0

def R (x : Nat) : Prop := value 1 4 (x+2) = 0

private theorem Zone.nz (h : Zone x r) (hr : 0 < r) : value 1 4 x ≠ 0 :=
  weight_pos.mp (Nat.lt_of_lt_of_le hr (h.high x (by omega) (by omega) rfl))

/-- Inheritance has no previous-centre alternative once the weight
hypothesis covers the 131-position local diagram. -/
theorem inheritance (h : Zone x 24) :
    (L x → 3 ∣ x ∧ L (x/3)) ∧ (R x → 3 ∣ x-5 ∧ R ((x-5)/3)) := by
  have hx := h.left
  have hw (i : Nat) (hi : i < 131) (h5 : 5 ∣ i) :
      24 ≤ weight 1 4 (x-105+i) := h.high _ (by omega) (by omega) (by omega)
  have e := Local.inherit_exceptions (n := x-105) (by omega) hw
  constructor
  · intro hl
    obtain ⟨hd,hz⟩ := e.1 ⟨by simp, by
      rw [Nat.div_one, show x-105+103 = x-2 by omega]; exact hl⟩
    refine ⟨by omega, ?_⟩
    unfold L
    rwa [show x/3-2 = (x-105+99)/3 by omega]
  · intro hr
    obtain ⟨hd,hz⟩ := e.2 ⟨by simp, by
      rw [Nat.div_one, show x-105+107 = x+2 by omega]; exact hr⟩
    refine ⟨by omega, ?_⟩
    unfold R
    rwa [show (x-5)/3+2 = (x-105+106)/3 by omega]

theorem left_residue (h : Zone x (25*3^k-1)) (he : L x) : 3^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ] at h ⊢
    have hp : 0 < 3^k := Nat.pow_pos (by decide)
    obtain ⟨ht,hl⟩ := (inheritance (h.trim (by omega))).1 he
    have hz : Zone (x/3) (25*3^k-1) := h.third (by omega) (by omega)
    have hd := Nat.mul_dvd_mul (Nat.dvd_refl 3) (ih hz hl)
    rw [Nat.mul_comm (3^k) 3]
    rwa [show 3*(x/3) = x by omega] at hd

theorem right_residue (h : Zone x (25*3^k-1)) (he : R x) : 3^k ∣ 2*x+5 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ] at h ⊢
    have hp : 0 < 3^k := Nat.pow_pos (by decide)
    have hx := h.left
    obtain ⟨ht,hr⟩ := (inheritance (h.trim (by omega))).2 he
    have hz : Zone (x-5) (3*(25*3^k-1)) := h.sub (by omega) (by omega) (by omega)
    have hq : Zone ((x-5)/3) (25*3^k-1) := hz.third (by omega) (by omega)
    have hd := Nat.mul_dvd_mul (Nat.dvd_refl 3) (ih hq hr)
    rw [Nat.mul_comm (3^k) 3]
    rwa [show 3*(2*((x-5)/3)+5) = 2*x+5 by omega] at hd

private theorem away {n q t : Nat} (hl : q*t < n) (hr : n < q*t+q) : ¬q ∣ n := by
  rintro ⟨j,rfl⟩
  by_cases he : j ≤ t
  · have := Nat.mul_le_mul_left q he
    omega
  · have hh := Nat.mul_le_mul_left q (show t+1 ≤ j by omega)
    rw [Nat.mul_succ] at hh
    omega

/-- Away from the multiples of the large power of three, all true zeros
of the expected two classes are present. -/
theorem regular {t : Nat} (h : Zone x (76*3^k))
    (hl : 3^k*t+5 < 2*x) (hr : 2*x+10 < 3^k*t+3^k) :
    value 1 4 (x-1) = 0 ∧ value 1 4 (x+1) = 0 := by
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have hx := h.left
  have h₀ : ¬ 3^k ∣ x := by
    intro he
    exact away (q := 3^k) (t := t) (by omega) (by omega) (Nat.dvd_mul_left_of_dvd he 2)
  have h₅ : ¬ 3^k ∣ x+5 := by
    intro he
    exact away (q := 3^k) (t := t) (by omega) (by omega) (Nat.dvd_mul_left_of_dvd he 2)
  have hm : ¬ 3^k ∣ 2*x-5 := away (t := t) (by omega) (by omega)
  have ha : ¬ 3^k ∣ 2*x+5 := away (t := t) (by omega) (by omega)
  have hz : Zone (x-5) (3*(25*3^k-1)) := h.sub (by omega) (by omega) (by omega)
  have ht : Zone (x+5) (3*(25*3^k-1)) := h.sub (by omega) (by omega) (by omega)
  constructor
  · apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨by rw [show x-1-4 = x-5 by omega]; exact hz.nz (by omega), ?_, ?_⟩
    · rw [show x-1-1 = x-2 by omega]
      exact fun he => h₀ (left_residue (h.trim (by omega)) he)
    intro g
    rcases gate_cases g with ⟨hd,e⟩ | ⟨hd,e⟩
    · have hq : Zone ((x-5)/2) (25*3^k-1) := hz.half (by omega) (by omega)
      have he : R ((x-5)/2) := by
        unfold R
        rwa [show (x-5)/2+2 = (x-1)/2 by omega]
      have hb := right_residue hq he
      rw [show 2*((x-5)/2)+5 = x by omega] at hb
      exact h₀ hb
    · have hq : Zone ((x+5)/3) (25*3^k-1) := ht.third (by omega) (by omega)
      have he : L ((x+5)/3) := by
        unfold L
        rwa [show (x+5)/3-2 = (x-1)/3 by omega]
      have hb := Nat.dvd_mul_left_of_dvd (left_residue hq he) 3
      rw [show 3*((x+5)/3) = x+5 by omega] at hb
      exact h₅ hb
  · apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨?_,by simpa using h.nz (by omega),?_⟩
    · rw [show x+1-4 = x-5+2 by omega]
      intro he
      have hb := right_residue (k := k) (hz.trim (by omega)) he
      rw [show 2*(x-5)+5 = 2*x-5 by omega] at hb
      exact hm hb
    intro g
    rcases gate_cases g with ⟨hd,e⟩ | ⟨hd,e⟩
    · have hq : Zone ((x+5)/2) (25*3^k-1) := ht.half (by omega) (by omega)
      have he : L ((x+5)/2) := by
        unfold L
        rwa [show (x+5)/2-2 = (x+1)/2 by omega]
      have hb := Nat.dvd_mul_left_of_dvd (left_residue hq he) 2
      rw [show 2*((x+5)/2) = x+5 by omega] at hb
      exact h₅ hb
    · have hq : Zone ((x-5)/3) (25*3^k-1) := hz.third (by omega) (by omega)
      have he : R ((x-5)/3) := by
        unfold R
        rwa [show (x-5)/3+2 = (x+1)/3 by omega]
      have hb := Nat.dvd_mul_left_of_dvd (right_residue hq he) 3
      rw [show 3*(2*((x-5)/3)+5) = 2*x+5 by omega] at hb
      exact ha hb


theorem Zone.pattern {len : Nat} (h : Zone x (77*3^k)) (hl : 2*len+23 ≤ 3^k) :
    let a := 3^k * (2*x/3^k) / 2 + 5
    Pattern 1 4 a (a+len) x := by
  have hx := h.left
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have ht := Nat.mod_add_div (2*x) (3^k)
  have hm := Nat.mod_lt (2*x) hp
  dsimp only
  intro z hz₁ hz₂ hf
  unfold flank at hf
  rcases hf with he|he
  · have hh : Zone (z+1) (76*3^k) := h.sub (by omega) (by omega) he
    simpa using (regular (t := 2*x/3^k) hh (by omega) (by omega)).1
  · have hh : Zone (z-1) (76*3^k) := h.sub (by omega) (by omega) (by omega)
    have hw := (regular (t := 2*x/3^k) hh (by omega) (by omega)).2
    rwa [show z-1+1=z by omega] at hw

private theorem initial_growth (n : Nat) : 5 * weight 1 4 n ≤ n + 60 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 5 ≤ n
    · have := Multiples.rise (u := 1) (v := 4) (by decide) (by decide) rfl hn
      have := ih (n-5) (by omega)
      omega
    · have := weight_le 1 4 n
      omega

private theorem previous (n t : Nat) (ht : 5*t ≤ n) :
    weight 1 4 n ≤ weight 1 4 (n-5*t) + t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have h₁ := Multiples.rise (u := 1) (v := 4) (by decide) (by decide) rfl
      (n := n) (by omega)
    have h₂ := ih (n-5) (by omega)
    rw [show n-5*(t+1) = n-5-5*t by omega]
    omega

theorem zone_of_weight (h : 3*r + 13 ≤ weight 1 4 x) : Zone (x-5*r) r := by
  have := initial_growth x
  refine ⟨by omega, ?_⟩
  intro y hl hr hm
  have he : x - 5*((x-y)/5) = y := by omega
  have hp := previous x ((x-y)/5) (by omega)
  rw [he] at hp
  omega

private theorem power (n : Nat) : ∃ k, n ≤ 3^k ∧ 3^k ≤ 3*(n+1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨k, hl, hr⟩ := ih
    by_cases ht : n+1 ≤ 3^k
    · exact ⟨k, ht, by omega⟩
    · have hp : 0 < 3^k := Nat.pow_pos (by decide)
      exact ⟨k+1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩


/-- A high projected weight gives a long pure interval strictly to the
left of the endpoint, in the phase prescribed by that endpoint. -/
theorem pattern_of_weight {len : Nat}
    (h : 1386 * (len+12) + 13 ≤ weight 1 4 x) :
    ∃ a, a + len < x ∧ x ≤ a + 2316 * (len+12) ∧ Pattern 1 4 a (a+len) x := by
  obtain ⟨k,hl,hr⟩ := power (2*len+23)
  let y := x-5*(77*3^k)
  have hz : Zone y (77*3^k) := zone_of_weight (by omega)
  have hy := hz.left
  have hp := Nat.mod_lt (2*y) (show 0 < 3^k by omega)
  have he := Nat.mod_add_div (2*y) (3^k)
  have hxy : y+5*(77*3^k)=x := by unfold y at *; omega
  let a := 3^k*(2*y/3^k)/2+5
  have ha : 2*a ≤ 3^k*(2*y/3^k)+10 := by unfold a; omega
  have hb : 3^k*(2*y/3^k)+9 ≤ 2*a := by unfold a; omega
  refine ⟨a,by omega,by omega,?_⟩
  intro z hz₁ hz₂ hf
  apply hz.pattern hl z hz₁ hz₂
  unfold flank at hf ⊢
  omega

end IMark.Long.Waves14
