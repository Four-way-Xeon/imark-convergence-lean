import IMark.Research.RayHeight
import IMark.Research.Transfer14Phase
import IMark.Research.Waves14
import IMark.Research.Later14

/-!
# A conditional classification of the first starred game

If pointwise convergence fails, all late zeros of the form 5n−2 are
given by a finite nonempty set of odd seeds multiplied by powers of
three. This one set determines the whole zero pattern on the tail.
The classification is conditional and does not assume that the
exceptional branch actually occurs.
-/

namespace IMark.Long.Rank.Phase14.Tail

open IMark.Long.Tracks
open OffsetGrid Waves14

variable {x y k n m b : Nat}

def event (n : Nat) : Prop := value 1 4 (5*n-2) = 0
def mirror (n : Nat) : Prop := value 1 4 (5*n+2) = 0
def left (n : Nat) : Prop := value 1 4 (5*n-1) = 0
def right (n : Nat) : Prop := value 1 4 (5*n+1) = 0
def doubled (n : Nat) : Prop := 2 ∣ n+1 ∧ event ((n+1)/2)

private structure Base (b : Nat) : Prop where
  pos : 10 ≤ b
  center : ∀ n, b ≤ n → value 1 4 (5*n) ≠ 0
  L : ∀ n, b ≤ n → event n → n%9 = 0 ∧ event (n/3)
  R : ∀ n, b ≤ n → mirror n → n%9 = 4 ∧ mirror ((n-1)/3)

private theorem base_of_weight {a : Nat}
    (ha : ∀ x, a ≤ x → 5 ∣ x → 224 ≤ weight 1 4 x) : Base (a+1200) := by
  let b := a+1200
  have high (n) (hn : b ≤ n) : Zone (5*n) 224 := by
    unfold b at hn
    refine ⟨by omega, ?_⟩
    intro y hy _ hr
    exact ha y (by omega) (by omega)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro n hn
    apply weight_pos.mp
    have := ha (5*n) (by omega) (by omega)
    omega
  · intro n hn he
    have hz := high n hn
    have hd : 9 ∣ 5*n := left_residue (k := 2) hz he
    have h₀ := ((inheritance (hz.trim (by decide : 24 ≤ 224))).1 he).2
    rw [show 5*n/3 = 5*(n/3) by omega] at h₀
    exact ⟨by omega, h₀⟩
  · intro n hn he
    have hz := high n hn
    have hd : 9 ∣ 2*(5*n)+5 := right_residue (k := 2) hz he
    have h₀ := ((inheritance (hz.trim (by decide : 24 ≤ 224))).2 he).2
    rw [show (5*n-5)/3 = 5*((n-1)/3) by omega] at h₀
    exact ⟨by omega, h₀⟩

private theorem not_at_double (hx : 0 < x) (he : 2*x = y) (hz : value 1 4 x = 0) :
    value 1 4 y ≠ 0 := by
  intro h
  exact quotient_ne (Or.inl rfl) hx (he.symm ▸ h) hz

private theorem not_at_triple (hx : 0 < x) (he : 3*x = y) (hz : value 1 4 x = 0) :
    value 1 4 y ≠ 0 := by
  intro h
  exact quotient_ne (Or.inr rfl) hx (he.symm ▸ h) hz

-- An even mirror would suppress its half. The half's residue forces it
-- to be a zero as no legal follower can be a zero there.
private theorem Base.even_mirror (h : Base b) (hn : 10*b ≤ n) (he : 2 ∣ n) :
    ¬ mirror n := by
  intro hr
  have hb := h.pos
  have hc := (h.R n (by omega) hr).1
  apply not_at_double (x := 5*(n/2)+1) (by omega) (by omega) _ hr
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_, by rw [Nat.add_sub_cancel]; exact h.center _ (by omega), ?_⟩
  · intro hz
    have : mirror (n/2-1) := by
      unfold mirror
      rw [show 5*(n/2-1)+2 = 5*(n/2)+1-4 by omega]
      exact hz
    have := (h.R _ (by omega) this).1
    omega
  · intro gate
    rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,_⟩
    · have : event ((n/2+1)/2) := by
        unfold event
        rw [show 5*((n/2+1)/2)-2 = (5*(n/2)+1)/2 by omega]
        exact hz
      have := (h.L _ (by omega) this).1
      omega
    · omega

-- The source of an odd mirror is even.
private theorem Base.no_mirror (h : Base b) (hn : 40*b ≤ n) : ¬ mirror n := by
  intro hr
  have hb := h.pos
  by_cases he : 2 ∣ n
  · exact h.even_mirror (by omega) he hr
  obtain ⟨hd,hp⟩ := h.R n (by omega) hr
  exact h.even_mirror (by omega) (by omega) hp

-- For a hypothetical even event the preceding mirror position would
-- be forced to be a zero by the two inherited events.
private theorem Base.odd (h : Base b) (hn : 200*b ≤ n) (hl : event n) :
    ¬ 2 ∣ n := by
  intro he
  have hb := h.pos
  obtain ⟨hc,ht⟩ := h.L n (by omega) hl
  have half_zero : event (n/2) := by
    have ha : value 1 4 (5*(n/2)-1) ≠ 0 :=
      fun z => not_at_double (by omega) (by omega) z hl
    apply Classical.byContradiction
    intro hz
    have gate := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (by omega) ha
      (by rw [show 5*(n/2)-1-4 = 5*(n/2-1) by omega]; exact h.center _ (by omega))
      (by rw [show 5*(n/2)-1-1 = 5*(n/2)-2 by omega]; exact hz)
    rcases gate_cases gate with ⟨hd,hq⟩|⟨hd,_⟩
    · apply h.no_mirror (n := (n/2-1)/2) (by omega)
      unfold mirror
      rwa [show 5*((n/2-1)/2)+2 = (5*(n/2)-1)/2 by omega]
    · omega
  apply h.no_mirror (n := n-1) (by omega)
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · intro z
    have h₀ : event (n-1) := by
      unfold event
      rwa [show 5*(n-1)-2 = 5*(n-1)+2-4 by omega]
    have := (h.L _ (by omega) h₀).1
    omega
  · exact not_at_double (by omega) (by omega) half_zero
  · intro gate
    rcases gate_cases gate with ⟨hd,_⟩|⟨_,hz⟩
    · omega
    · have hnz := add_u_ne (by decide : 0 < 1) (show value 1 4 (5*(n/3)-2) = 0 from ht)
      apply hnz
      rwa [show 5*(n/3)-2+1 = (5*(n-1)+2)/3 by omega]

private theorem Base.propagate (h : Base b) (hn : 200*b ≤ n) (hl : event n) :
    event (3*n) := by
  have hb := h.pos
  have ho := h.odd hn hl
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · exact not_at_triple (by omega) (by omega) hl
  · rw [show 5*(3*n)-2-1 = 5*(3*n-1)+2 by omega]
    exact h.no_mirror (by omega)
  · intro gate
    rcases gate_cases gate with ⟨hd,_⟩|⟨hd,_⟩ <;> omega

private theorem Base.left_rule (h : Base b) (hn : 900*b ≤ n) :
    left n ↔ ¬ event n ∧ ¬ event (n+1) := by
  have hb := h.pos
  constructor
  · intro hz
    unfold left at hz
    refine ⟨?_,?_⟩
    · have he := sub_u_ne (by decide : 0 < 1) (by omega) hz
      rwa [show 5*n-1-1 = 5*n-2 by omega] at he
    · have he := add_v_ne (by decide : 0 < 4) hz
      rwa [show 5*n-1+4 = 5*(n+1)-2 by omega] at he
  · rintro ⟨h₀,h₁⟩
    apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
    refine ⟨?_,?_,?_⟩
    · rw [show 5*n-1-4 = 5*(n-1) by omega]
      exact h.center _ (by omega)
    · rw [show 5*n-1-1 = 5*n-2 by omega]
      exact h₀
    · intro gate
      rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,hz⟩
      · apply h.no_mirror (n := (n-1)/2) (by omega)
        unfold mirror
        rwa [show 5*((n-1)/2)+2 = (5*n-1)/2 by omega]
      · apply h₁
        have ht : event ((n+1)/3) := by
          unfold event
          rwa [show 5*((n+1)/3)-2 = (5*n-1)/3 by omega]
        have he := h.propagate (by omega) ht
        rwa [show 3*((n+1)/3) = n+1 by omega] at he

private theorem Base.right_rule (h : Base b) (hn : 900*b ≤ n) :
    right n ↔ ¬ doubled n := by
  have hb := h.pos
  constructor
  · rintro hz ⟨he,ht⟩
    exact not_at_double (by omega) (by omega) ht hz
  · intro hd
    apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
    refine ⟨?_,?_,?_⟩
    · rw [show 5*n+1-4 = 5*(n-1)+2 by omega]
      exact h.no_mirror (by omega)
    · rw [Nat.add_sub_cancel]
      exact h.center _ (by omega)
    · intro gate
      rcases gate_cases gate with ⟨he,hz⟩|⟨he,hz⟩
      · apply hd
        refine ⟨by omega,?_⟩
        unfold event
        rwa [show 5*((n+1)/2)-2 = (5*n+1)/2 by omega]
      · apply h.no_mirror (n := (n-1)/3) (by omega)
        unfold mirror
        rwa [show 5*((n-1)/3)+2 = (5*n+1)/3 by omega]

/-- The indicator of the single event at 5n−2 determines all five
residue classes once n is large. -/
structure Law (b : Nat) : Prop where
  pos : 0 < b
  center : ∀ n, b ≤ n → value 1 4 (5*n) ≠ 0
  right_off : ∀ n, b ≤ n → ¬ mirror n
  odd : ∀ n, b ≤ n → event n → ¬ 2 ∣ n
  triple : ∀ n, b ≤ n → (event n ↔ 3 ∣ n ∧ event (n/3))
  left_rule : ∀ n, b ≤ n → (left n ↔ ¬ event n ∧ ¬ event (n+1))
  right_rule : ∀ n, b ≤ n → (right n ↔ ¬ doubled n)

private theorem law_of_base {r : Nat} (hr : Base r) : Law (900*r) := by
  have hp := hr.pos
  refine ⟨by omega, ?_, ?_, ?_, ?_, fun _ => hr.left_rule, fun _ => hr.right_rule⟩
  · exact fun n hn => hr.center n (by omega)
  · exact fun n hn => hr.no_mirror (by omega)
  · exact fun n hn => hr.odd (by omega)
  · intro n hn
    constructor
    · intro he
      obtain ⟨hd,ht⟩ := hr.L n (by omega) he
      exact ⟨by omega,ht⟩
    · rintro ⟨hd,he⟩
      have hz := hr.propagate (by omega) he
      rwa [Nat.mul_div_cancel' hd] at hz

/-- A uniform lower bound on centre weights suffices for the ray law.
The caller may choose any available height estimate. -/
theorem classify_of_height (N : Nat)
    (h : ∀ x, N ≤ x → 5 ∣ x → 224 ≤ weight 1 4 x) :
    Law (900*(N+1200)) :=
  law_of_base (base_of_weight h)

/-- Explicit starting index of the ray law given a cutoff for centre hits. -/
def tailStart (N : Nat) := 900*(3^224*(N+5)+1200)

theorem tailStart_le (N : Nat) (hn : 1 ≤ N) : tailStart N ≤ 3^3000 * N := by
  unfold tailStart
  omega

/-- The classification with a computable starting index. -/
theorem classify_at (N : Nat) (h : ∀ x, N ≤ x → 5 ∣ x → value 1 4 x ≠ 0) :
    Law (tailStart N) := by
  apply law_of_base
  apply base_of_weight
  exact fun x hx hd => weight_after h 224 x (Nat.le_trans hx (Nat.le_add_right _ _)) hd

theorem classify (h : NoFive) : ∃ b, Law b := by
  obtain ⟨N,hn⟩ := h
  exact ⟨_,classify_at N hn⟩

theorem Law.mult (h : Law b) (hn : b ≤ n) : event (3*n) ↔ event n := by
  rw [h.triple _ (by omega), Nat.mul_div_cancel_left n (by decide : 0 < 3)]
  exact and_iff_right (Nat.dvd_mul_right _ _)

/-- All event indices are generated by the finite set of seeds in [b,3b). -/
def Ray (b n : Nat) : Prop :=
  ∃ r k, b ≤ r ∧ r < 3*b ∧ event r ∧ n = r * 3^k

theorem Law.ray (h : Law b) (hn : b ≤ n) : event n ↔ Ray b n := by
  constructor
  · intro he
    induction n using Nat.strongRecOn with
    | ind m ih =>
      by_cases hs : m < 3*b
      · exact ⟨m,0,hn,hs,he,by simp⟩
      obtain ⟨hd,ht⟩ := (h.triple m hn).mp he
      have := h.pos
      obtain ⟨r,k,hr,hb,h₀,hk⟩ := ih (m/3) (by omega) (by omega) ht
      refine ⟨r,k+1,hr,hb,h₀,?_⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← hk]
      omega
  · rintro ⟨r,k,hr,_,he,rfl⟩
    clear hn
    induction k with
    | zero => simpa using he
    | succ k ih =>
      have hl := Nat.le_mul_of_pos_right r (Nat.pow_pos (by decide : 0 < 3) : 0 < 3^k)
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3]
      exact (h.mult (by omega)).mpr ih

/-- At least one seed survives. Otherwise the entire late zero sequence
would be periodic with period five. -/
theorem Law.nonempty (h : Law b) : ∃ r, b ≤ r ∧ r < 3*b ∧ event r := by
  obtain ⟨m,hm,_,hz,hres⟩ := Later14.interval (N := 5*b+73) (by omega)
  rcases hres with hd|hr
  · exact False.elim (h.center (m/5) (by omega) (by rwa [Nat.mul_div_cancel' hd]))
  · have he : event ((m+2)/5) := by
      unfold event
      rwa [show 5*((m+2)/5)-2 = m by omega]
    obtain ⟨r,_,hb,hl,he',_⟩ := (h.ray (by omega)).mp he
    exact ⟨r,hb,hl,he'⟩

/-- Eventual absence of zero-valued multiples of five and the whole
description are equivalent. -/
theorem classification_iff : NoFive ↔ ∃ b, Law b := by
  constructor
  · exact classify
  · rintro ⟨b,h⟩
    refine ⟨5*b, ?_⟩
    intro m hm hd
    have he := h.center (m/5) (by omega)
    rwa [Nat.mul_div_cancel' hd] at he

theorem failure_iff : ¬ Pointwise 1 4 ↔ ∃ b, Law b :=
  not_pointwise_iff.trans classification_iff

end IMark.Long.Rank.Phase14.Tail
