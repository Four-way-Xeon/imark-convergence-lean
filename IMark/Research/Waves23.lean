import IMark.Research.Grid23
import IMark.Research.Multiples

/-!
# Local propagation of off-pattern zeros in the (2,3) game

The desired pattern has zeros two and three places after a centre.
We follow the possible exceptions immediately to the left and right
of the centre. In an interval of large weights these exceptions can
only arise from specific earlier exceptions at smaller scales.
-/

namespace IMark.Long.Waves23

open Tracks OffsetGrid

variable {x y r s k : Nat}

/-- A two-sided interval on one residue class, with a lower bound on
all weights in the interval. The radius counts steps of length five. -/
structure Zone (x r : Nat) : Prop where
  left : 5*r < x
  high : ∀ y, x ≤ y + 5*r → y ≤ x + 5*r → y % 5 = x % 5 → r ≤ weight 2 3 y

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
  have hz := weight_pos.mp (show 0 < weight 2 3 (2*z) by omega)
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
  have hz := weight_pos.mp (show 0 < weight 2 3 (3*z) by omega)
  rw [weight_eq hz, third_exact (Nat.dvd_mul_right 3 z),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hw
  omega

abbrev L := Grid.leftBit

def R (x : Nat) : Prop := value 2 3 (x+1) = 0

private theorem Zone.nz (h : Zone x r) (hr : 0 < r) : value 2 3 x ≠ 0 :=
  weight_pos.mp (Nat.lt_of_lt_of_le hr (h.high x (by omega) (by omega) rfl))

/-- At least one of the two ordinary residues must be occupied. -/
theorem Zone.pair (h : Zone x 2) :
    value 2 3 (x+2) = 0 ∨ value 2 3 (x+3) = 0 := by
  have hw := h.high (x+5) (by omega) (by omega) (by omega)
  have hz := weight_pos.mp (show 0 < weight 2 3 (x+5) by omega)
  have hg := gate_free (u := 2) (v := 3) (by decide) (by decide) rfl
    (t := 0) (m := x+5) (n := x+5) (by simp) (by omega)
  by_cases h₂ : value 2 3 (x+2) = 0
  · exact Or.inl h₂
  right
  by_cases h₃ : value 2 3 (x+3) = 0
  · exact h₃
  exact False.elim (hg (gate_of_ne (by decide) (by decide) (by omega) hz
    (by rwa [show x+5-3 = x+2 by omega]) (by rwa [show x+5-2 = x+3 by omega])))

theorem Zone.afterL (h : Zone x 2) (he : L x) : value 2 3 (x+3) = 0 := by
  have := h.left
  rcases h.pair with h₂ | h₃
  · apply False.elim
    apply add_v_ne (by decide) he
    rwa [show x-1+3 = x+2 by omega]
  · exact h₃

theorem Zone.afterR (h : Zone x 2) (he : R x) : value 2 3 (x+2) = 0 := by
  rcases h.pair with h₂ | h₃
  · exact h₂
  · exact False.elim (add_u_ne (by decide) he h₃)

/-- A new left exception has to come from a third. The other possible
source would also block the exception itself. -/
private theorem bornL (h : Zone x 20) (he : L x) (hp : ¬ L (x-5)) :
    3 ∣ x ∧ L (x/3) := by
  have := h.left
  have h₃ : value 2 3 (x-3) ≠ 0 := by
    rw [show x-3 = x-1-2 by omega]
    exact sub_u_ne (by decide) (by omega) he
  have hg := gate_of_ne (by decide) (by decide) (by omega) h₃
    (by rw [show x-3-3 = x-5-1 by omega]; exact hp)
    (by rw [show x-3-2 = x-5 by omega]
        exact (h.sub (s := 1) (by omega) (by omega) (by omega)).nz (by decide))
  rcases gate_cases hg with ⟨hd, hz⟩ | ⟨hd, hz⟩
  · let z := (x-5)/2
    have hz' : Zone z 2 :=
      (h.sub (y := x-5) (s := 4) (by omega) (by omega) (by omega)).half
        (by unfold z; omega) (by decide)
    have hb : R z := by
      unfold R z
      rwa [show (x-5)/2+1 = (x-3)/2 by omega]
    apply False.elim
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ (hz'.afterR hb)
    rwa [show 2*(z+2) = x-1 by unfold z; omega]
  · refine ⟨by omega, ?_⟩
    change value 2 3 (x/3-1) = 0
    rwa [show x/3-1 = (x-3)/3 by omega]

private theorem bornR (h : Zone x 20) (he : R x) (hp : ¬ R (x-5)) :
    2 ∣ x ∧ L (x/2) := by
  have := h.left
  have h₂ : value 2 3 (x-2) ≠ 0 := by
    rw [show x-2 = x+1-3 by omega]
    exact sub_v_ne (by decide) (by omega) he
  have hg := gate_of_ne (by decide) (by decide) (by omega) h₂
    (by rw [show x-2-3 = x-5 by omega]
        exact (h.sub (s := 1) (by omega) (by omega) (by omega)).nz (by decide))
    (by rw [show x-2-2 = x-5+1 by omega]; exact hp)
  rcases gate_cases hg with ⟨hd, hz⟩ | ⟨hd, hz⟩
  · refine ⟨by omega, ?_⟩
    change value 2 3 (x/2-1) = 0
    rwa [show x/2-1 = (x-2)/2 by omega]
  · let z := (x-5)/3
    have hz' : Zone z 2 :=
      (h.sub (y := x-5) (s := 6) (by omega) (by omega) (by omega)).third
        (by unfold z; omega) (by decide)
    have hb : R z := by
      unfold R z
      rwa [show (x-5)/3+1 = (x-2)/3 by omega]
    apply False.elim
    apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ (hz'.afterR hb)
    rwa [show 3*(z+2) = x+1 by unfold z; omega]

private theorem stopL (h : Zone x 20) (hd : 3 ∣ x) (he : L (x/3)) :
    ¬ L (x+10) := by
  intro hz
  have ht : Zone (x/3) 2 := h.third (by omega) (by decide)
  apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ (ht.afterL he)
  rwa [show 3*(x/3+3) = x+10-1 by omega]

private theorem stopR (h : Zone x 20) (hd : 2 ∣ x) (he : L (x/2)) :
    ¬ R (x+5) := by
  intro hz
  have ht : Zone (x/2) 2 := h.half (by omega) (by decide)
  apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ (ht.afterL he)
  rwa [show 2*(x/2+3) = x+5+1 by omega]

private theorem anchor (h : Zone x 20) (hd : 36 ∣ x) : Grid.Aligned 2 3 x (0+2) := by
  have hw := h.high x (by omega) (by omega) rfl
  refine ⟨hd, project (by decide) (by decide) rfl hd (t := 0) (n := x) (by simp) ?_⟩
  simp only [budget]
  omega

/-- A left exception is at its source or one step beyond it. A multiple
of 36 in the preceding 37 steps rules out an inherited initial state. -/
theorem originL (h : Zone x 60) (he : L x) :
    (3 ∣ x ∧ L (x/3)) ∨ (L (x-5) ∧ 3 ∣ x-5 ∧ L ((x-5)/3)) := by
  have hx := h.left
  apply Classical.byContradiction
  intro hb
  have all (j : Nat) (hj : j ≤ 37) : L (x-5*j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero => simpa using he
      | succ j =>
        let y := x-5*j
        have hy : Zone y 20 := h.sub (by unfold y; omega) (by unfold y; omega)
          (by unfold y; omega)
        have hy' : L y := ih j (by omega) (by omega)
        rw [show x-5*(j+1) = y-5 by unfold y; omega]
        apply Classical.byContradiction
        intro hp
        obtain ⟨hd, hz⟩ := bornL hy hy' hp
        by_cases h₀ : j = 0
        · have ha : 3 ∣ x ∧ L (x/3) := by simpa [y, h₀] using And.intro hd hz
          exact hb (Or.inl ha)
        by_cases h₁ : j = 1
        · have ha : L (x-5) ∧ 3 ∣ x-5 ∧ L ((x-5)/3) := by
            simpa [y, h₁] using And.intro hy' (And.intro hd hz)
          exact hb (Or.inr ha)
        apply stopL hy hd hz
        rw [show y+10 = x-5*(j-2) by unfold y; omega]
        exact ih _ (by omega) (by omega)
  obtain ⟨m, t, _, hd, hmt, ht⟩ := OffsetGrid.round (n := x-10) (k := 2) (by omega)
  have hm : Zone m 20 := h.sub (by omega) (by omega) (by omega)
  have hl : L m := by
    rw [show m = x-5*(t+2) by omega]
    exact all _ (by omega)
  have hs := (anchor hm hd).third23.mp hl
  apply stopL hm (by omega) hs
  rw [show m+10 = x-5*t by omega]
  exact all _ (by omega)

/-- A right exception can only occur at its source. -/
theorem originR (h : Zone x 60) (he : R x) : 2 ∣ x ∧ L (x/2) := by
  have hx := h.left
  apply Classical.byContradiction
  intro hb
  have all (j : Nat) (hj : j ≤ 36) : R (x-5*j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero => simpa using he
      | succ j =>
        let y := x-5*j
        have hy : Zone y 20 := h.sub (by unfold y; omega) (by unfold y; omega)
          (by unfold y; omega)
        have hy' : R y := ih j (by omega) (by omega)
        rw [show x-5*(j+1) = y-5 by unfold y; omega]
        apply Classical.byContradiction
        intro hp
        obtain ⟨hd, hz⟩ := bornR hy hy' hp
        by_cases h₀ : j = 0
        · apply hb
          simpa [y, h₀] using And.intro hd hz
        apply stopR hy hd hz
        rw [show y+5 = x-5*(j-1) by unfold y; omega]
        exact ih _ (by omega) (by omega)
  obtain ⟨m, t, _, hd, hmt, ht⟩ := OffsetGrid.round (n := x-5) (k := 2) (by omega)
  have hm : Zone m 20 := h.sub (by omega) (by omega) (by omega)
  have hl : R m := by
    rw [show m = x-5*(t+1) by omega]
    exact all _ (by omega)
  have hs := (anchor hm hd).one23.mp hl
  apply stopR hm (by omega) hs
  rw [show m+5 = x-5*t by omega]
  exact all _ (by omega)

private theorem allowed (h : Zone x 60) (he : L x) : x%3 ≠ 1 := by
  have := h.left
  rcases originL h he with ⟨hd, _⟩ | ⟨_, hd, _⟩ <;> omega

/-- The hypothetical odd multiple of three would have to inherit an
exception from an eighth after shifting back one step. -/
private theorem odd_source (h : Zone x 300) (he : L x) (ho : ¬2 ∣ x) (hd : 3 ∣ x) :
    8 ∣ x-5 ∧ L ((x-5)/8) := by
  have hx := h.left
  have hs : Zone (x-5) 240 := h.sub (by omega) (by omega) (by omega)
  have h₆ : value 2 3 (x-6) ≠ 0 := by
    intro hz
    have he' : L (x-5) := by
      change value 2 3 (x-5-1) = 0
      rwa [show x-5-1 = x-6 by omega]
    exact allowed (hs.trim (by decide)) he' (by omega)
  have h₄ : value 2 3 (x-4) ≠ 0 := by
    rw [show x-4 = x-1-3 by omega]
    exact sub_v_ne (by decide) (by omega) he
  have z₇ : value 2 3 (x-7) = 0 := by
    by_cases hz : value 2 3 (x-7) = 0
    · exact hz
    have := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h₄
      (by rwa [show x-4-3 = x-7 by omega]) (by rwa [show x-4-2 = x-6 by omega]))
    omega
  have hy : Zone ((x-5)/2) 120 := hs.half (by omega) (by decide)
  have hq : value 2 3 ((x-1)/2) ≠ 0 := by
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega)
    rwa [show 2*((x-1)/2) = x-1 by omega]
  have hg := gate_of_ne (by decide) (by decide) (by omega) hq
    (by apply quotient_ne (d := 2) (Or.inl rfl) (by omega)
        rwa [show 2*((x-1)/2-3) = x-7 by omega])
    (by rw [show (x-1)/2-2 = (x-5)/2 by omega]; exact hy.nz (by decide))
  rcases gate_cases hg with ⟨hd', hz⟩ | ⟨hd', _⟩
  · have hz' : Zone ((x-5)/4) 60 := hy.half (by omega) (by decide)
    have hr : R ((x-5)/4) := by
      unfold R
      rwa [show (x-5)/4+1 = (x-1)/2/2 by omega]
    obtain ⟨ha, hb⟩ := originR hz' hr
    exact ⟨by omega, by simpa only [Nat.div_div_eq_div_mul] using hb⟩
  · omega

/-- Odd multiples of three cannot carry a left exception. Applying
`odd_source` twice would give incompatible residues modulo eight.
Applying it once leaves an impossible residue modulo nine. -/
theorem odd_excluded (h : Zone x 1800) (he : L x) (ho : ¬2 ∣ x) : ¬3 ∣ x := by
  intro hd
  have hx := h.left
  obtain ⟨h8, hz⟩ := odd_source (h.trim (by decide)) he ho hd
  have hq : Zone (x/3) 300 := h.third (by omega) (by decide)
  have hqL : L (x/3) := by
    rcases originL (h.trim (by decide)) he with ⟨_, hz⟩ | ⟨_, hd', _⟩
    · exact hz
    · omega
  have hqn : ¬3 ∣ x/3 := by
    intro hq3
    have := (odd_source hq hqL (by omega) hq3).1
    omega
  have hqr := allowed (hq.trim (by decide)) hqL
  have hmod : x/3 % 3 = 2 := by omega
  let z := (x-5)/8
  have hz9 : z % 9 = 8 := by unfold z; omega
  have hs : Zone (x-5) 1448 := h.sub (by omega) (by omega) (by omega)
  have hs₂ : Zone ((x-5)/2) 724 := hs.half (by omega) (by decide)
  have hs₄ : Zone ((x-5)/4) 362 := hs₂.half (by omega) (by decide)
  have hs₈ : Zone z 181 := hs₄.half (by unfold z; omega) (by decide)
  have hzl := hs₈.left
  rcases originL (hs₈.trim (by decide)) hz with ⟨h3, _⟩ | ⟨_, h3, hl⟩
  · omega
  · have hz' : Zone (z-5) 180 := hs₈.sub (by omega) (by omega) (by omega)
    have hstep : Zone ((z-5)/3) 60 := hz'.third (by omega) (by decide)
    exact allowed hstep hl (by omega)

/-- Every left exception at an even centre is inherited by exact
division by three. -/
theorem even_source (h : Zone x 2000) (he : L x) (hd : 2 ∣ x) :
    3 ∣ x ∧ L (x/3) := by
  have hx := h.left
  rcases originL (h.trim (by decide)) he with hz | ⟨hl, ht, _⟩
  · exact hz
  · have hp : Zone (x-5) 1800 := h.sub (by omega) (by omega) (by omega)
    exact False.elim (odd_excluded hp hl (by omega) ht)

private theorem even_tower (h : Zone x (2000 * 3^k)) (he : L x) (hd : 2 ∣ x) :
    3^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ] at h ⊢
    have hp : 0 < 3^k := Nat.pow_pos (by decide)
    obtain ⟨ht, hl⟩ := even_source (h.trim (by omega)) he hd
    have hq : Zone (x/3) (2000 * 3^k) := h.third (by omega) (by omega)
    have hq' := ih hq hl (by omega)
    rw [Nat.mul_comm (3^k) 3]
    have hh : 3 * 3^k ∣ 3 * (x/3) := Nat.mul_dvd_mul (Nat.dvd_refl 3) hq'
    rwa [show 3 * (x/3) = x by omega] at hh

/-- Only two residues modulo a large power of three can carry a left
exception. The second possibility is exactly one step after the first. -/
theorem left_residues (h : Zone x (2100 * 3^k)) (he : L x) :
    3^k ∣ x ∨ 3^k ∣ x-5 := by
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have hx := h.left
  by_cases hd : 2 ∣ x
  · exact Or.inl (even_tower (h.trim (by omega)) he hd)
  have hn := odd_excluded (h.trim (by omega)) he hd
  rcases originL (h.trim (by omega)) he with ⟨ht, _⟩ | ⟨hl, _⟩
  · exact False.elim (hn ht)
  · have hs : Zone (x-5) (2000 * 3^k) := h.sub (by omega) (by omega) (by omega)
    exact Or.inr (even_tower hs hl (by omega))

theorem right_residues (h : Zone x (4200 * 3^k)) (he : R x) :
    3^k ∣ x ∨ 3^k ∣ x-10 := by
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have hx := h.left
  obtain ⟨hd, hl⟩ := originR (h.trim (by omega)) he
  have hq : Zone (x/2) (2100 * 3^k) := h.half (by omega) (by omega)
  rcases left_residues hq hl with hz | hz
  · left
    rw [show x = 2*(x/2) by omega]
    exact Nat.dvd_mul_left_of_dvd hz 2
  · right
    rw [show x-10 = 2*(x/2-5) by omega]
    exact Nat.dvd_mul_left_of_dvd hz 2

/-- All possible missing zeros are within this fixed-width window
around a multiple of the power of three. -/
def Near (x k : Nat) : Prop :=
  ∃ z, 3^k ∣ z ∧ z ≤ x+5 ∧ x ≤ z+30

theorem regular (h : Zone x (13000 * 3^k)) (hn : ¬Near x k) :
    value 2 3 (x+2) = 0 ∧ value 2 3 (x+3) = 0 := by
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have hx := h.left
  have hs : Zone (x+5) (12999 * 3^k) := h.sub (by omega) (by omega) (by omega)
  have hnz := h.nz (by omega)
  have hl : ¬L x := by
    intro he
    rcases left_residues (k := k) (h.trim (by omega)) he with hz | hz
    · exact hn ⟨_, hz, by omega, by omega⟩
    · exact hn ⟨_, hz, by omega, by omega⟩
  have hr : ¬R x := by
    intro he
    rcases right_residues (k := k) (h.trim (by omega)) he with hz | hz
    · exact hn ⟨_, hz, by omega, by omega⟩
    · exact hn ⟨_, hz, by omega, by omega⟩
  constructor
  · apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨by rw [show x+2-3 = x-1 by omega]; exact hl,
      by rw [show x+2-2 = x by omega]; exact hnz, ?_⟩
    intro g
    rcases gate_cases g with ⟨hd, hz⟩ | ⟨hd, hz⟩
    · have hq : Zone (x/2) (4200 * 3^k) := h.half (by omega) (by omega)
      have hb : R (x/2) := by unfold R; rwa [show x/2+1 = (x+2)/2 by omega]
      rcases right_residues hq hb with hd' | hd'
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 2, by omega, by omega⟩
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 2, by omega, by omega⟩
    · have hq : Zone ((x+5)/3) (2100 * 3^k) := hs.third (by omega) (by omega)
      have hb : L ((x+5)/3) := by
        change value 2 3 ((x+5)/3-1) = 0
        rwa [show (x+5)/3-1 = (x+2)/3 by omega]
      rcases left_residues hq hb with hd' | hd'
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 3, by omega, by omega⟩
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 3, by omega, by omega⟩
  · apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨by rw [show x+3-3 = x by omega]; exact hnz,
      by rw [show x+3-2 = x+1 by omega]; exact hr, ?_⟩
    intro g
    rcases gate_cases g with ⟨hd, hz⟩ | ⟨hd, hz⟩
    · have hq : Zone ((x+5)/2) (2100 * 3^k) := hs.half (by omega) (by omega)
      have hb : L ((x+5)/2) := by
        change value 2 3 ((x+5)/2-1) = 0
        rwa [show (x+5)/2-1 = (x+3)/2 by omega]
      rcases left_residues hq hb with hd' | hd'
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 2, by omega, by omega⟩
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 2, by omega, by omega⟩
    · have hq : Zone (x/3) (4200 * 3^k) := h.third (by omega) (by omega)
      have hb : R (x/3) := by unfold R; rwa [show x/3+1 = (x+3)/3 by omega]
      rcases right_residues hq hb with hd' | hd'
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 3, by omega, by omega⟩
      · exact hn ⟨_, Nat.dvd_mul_left_of_dvd hd' 3, by omega, by omega⟩

private theorem away {j : Nat} (hl : 3^k * j + 30 < x) (hr : x+5 < 3^k * j + 3^k) :
    ¬ Near x k := by
  rintro ⟨z, ⟨a, rfl⟩, hz, hz'⟩
  by_cases ha : a ≤ j
  · have := Nat.mul_le_mul_left (3^k) ha
    omega
  · have ht := Nat.mul_le_mul_left (3^k) (show j+1 ≤ a by omega)
    rw [Nat.mul_succ] at ht
    omega

theorem Zone.pattern (h : Zone x (13001 * 3^k)) :
    Pattern 2 3 (3^k * (x/3^k) + 35) (3^k * (x/3^k) + 3^k - 6) x := by
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have hx := h.left
  have hx' := Nat.mod_add_div x (3^k)
  have hx'' := Nat.mod_lt x hp
  intro z hl hr hf
  unfold flank at hf
  rcases hf with h₃ | h₂
  · have hq : Zone (z-3) (13000 * 3^k) := h.sub (by omega) (by omega) (by omega)
    have ht := (regular hq (away (j := x/3^k) (by omega) (by omega))).2
    rwa [show z-3+3 = z by omega] at ht
  · have hq : Zone (z-2) (13000 * 3^k) := h.sub (by omega) (by omega) (by omega)
    have ht := (regular hq (away (j := x/3^k) (by omega) (by omega))).1
    rwa [show z-2+2 = z by omega] at ht

private theorem initial_growth (n : Nat) : 5 * weight 2 3 n ≤ n + 60 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 5 ≤ n
    · have := Multiples.rise (u := 2) (v := 3) (by decide) (by decide) rfl hn
      have := ih (n-5) (by omega)
      omega
    · have := weight_le 2 3 n
      omega

private theorem previous (n t : Nat) (ht : 5*t ≤ n) :
    weight 2 3 n ≤ weight 2 3 (n-5*t) + t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have h₁ := Multiples.rise (u := 2) (v := 3) (by decide) (by decide) rfl
      (n := n) (by omega)
    have h₂ := ih (n-5) (by omega)
    rw [show n-5*(t+1) = n-5-5*t by omega]
    omega

theorem zone_of_weight (h : 3*r + 13 ≤ weight 2 3 x) : Zone (x-5*r) r := by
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

/-- A linear lower bound on the available pattern length in terms of
one large projected weight. The numerical constants are not optimized.
The entire pattern lies in the preceding guaranteed nonzero progression's
span, and its centre has the same residue as the original endpoint. -/
theorem pattern_of_weight {len : Nat}
    (h : 117009 * (len+42) + 13 ≤ weight 2 3 x) :
    ∃ a, a + len < x ∧ x ≤ a + 195018 * (len+42) ∧ Pattern 2 3 a (a+len) x := by
  obtain ⟨k, hl, hr⟩ := power (len+41)
  let y := x - 5 * (13001 * 3^k)
  have hz : Zone y (13001 * 3^k) := zone_of_weight (by omega)
  have hy := hz.left
  have hp := Nat.mod_lt y (show 0 < 3^k by omega)
  have he := Nat.mod_add_div y (3^k)
  have hxy : y + 5*(13001 * 3^k) = x := by unfold y at *; omega
  refine ⟨3^k * (y/3^k) + 35, by omega, by omega, ?_⟩
  intro z hz₁ hz₂ hf
  apply hz.pattern z hz₁ (by omega)
  unfold flank at hf ⊢
  omega

end IMark.Long.Waves23
