import IMark.Research.PairedWing23
import IMark.Research.FirstEvent23

/-!
# Propagation to the right of the paired exception

A short list of prescribed bits at the anchor and a regular interval
on the half row restore the ordinary phase on an expanding right
interval. The proof keeps the exceptional left zero at the moving
centre as well as the ordinary zero two places before it.
-/

namespace IMark.Long.PairedSpread23

open Tracks

variable {b x y w k t H : Nat}

abbrev Z (x : Nat) := value 2 3 x = 0

/-- The input from the local paired pattern on the middle row. -/
structure Hypotheses (H : Nat) : Prop where
  large : 100 ≤ H
  six : 6 ∣ H
  lower : Background (5*(H/2))
  at29 : Z (5*H+29)
  at59 : Z (2*(5*H)+59)
  at60 : Z (2*(5*H)+60)
  miss80 : ∀ j, ¬ Z (5*H*3^j+80)
  miss85 : ∀ j, ¬ Z (5*H*3^j+85)

theorem no_double {m n : Nat} (h : Z n) (hp : 0 < n) (e : m = 2*n) : ¬ Z m := by
  intro z
  rw [e] at z
  exact quotient_ne (Or.inl rfl) hp z h

theorem no_triple {m n : Nat} (h : Z n) (hp : 0 < n) (e : m = 3*n) : ¬ Z m := by
  intro z
  rw [e] at z
  exact quotient_ne (Or.inr rfl) hp z h

/-- The left zero is propagated through the exact third of y−3.
The half row excludes the other subtraction option. -/
theorem next_left (hy : 200 ≤ y) (hd : 30 ∣ y) (l : Z (y/3-1))
    (half : Z (y/2-2)) : Z (y-1) := by
  apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ y-1)).mpr
  refine ⟨no_double half (by omega) (by omega),no_triple l (by omega) (by omega),?_⟩
  intro g
  have := gate_dvd g
  omega

theorem after_three (hy : 200 ≤ y) (hd : 30 ∣ y) (l : Z (y/3-1))
    (hl : Z (y-1)) (hn : ¬ Z y) : Z (y+3) := by
  apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ y+3)).mpr
  refine ⟨by simpa using hn,?_,?_⟩
  · rw [show y+3-2 = y-1+2 by omega]
    exact add_u_ne (by decide) hl
  · intro g
    rcases gate_cases g with ⟨_,_⟩ | ⟨hd',hz⟩
    · omega
    apply add_u_ne (by decide : 0 < 2) l
    rwa [show y/3-1+2 = (y+3)/3 by omega]

theorem after_eight (hd : 30 ∣ y) (h₃ : Z (y+3)) (hn : ¬ Z (y/2+4)) :
    Z (y+8) := by
  apply (real_step (by decide : 0 < 2) (by decide : 2 < 3) h₃).2.2.mpr
  intro g
  rcases gate_cases g with ⟨_,h⟩ | ⟨_,_⟩
  · apply hn
    rwa [show y/2+4 = (y+3+(2+3))/2 by omega]
  omega

/-- The third gap in the half row is only needed at a multiple of six. -/
theorem quiet (hk : 200 ≤ k) (hm : 5 ∣ k)
    (prev : ¬ Z (k-5)) (earlier : ¬ Z (k-10))
    (h₁ : Pair (5*(k/10)-5)) (h₂ : 30 ∣ k → Pair (5*(k/10)-10)) : ¬ Z k := by
  have e := FirstEvent23.first (k := k/5) (by omega)
    (by rw [show 5*(k/5-1) = k-5 by omega]; exact prev)
    (by rw [show 5*(k/5-2) = k-10 by omega]; exact earlier)
    (by rw [show 5*(k/5/2)-3 = 5*(k/10)-5+2 by omega]; exact h₁.1)
    (by rw [show 5*(k/5/2)-2 = 5*(k/10)-5+3 by omega]; exact h₁.2)
    (fun h => by rw [show 5*(k/5/2)-7 = 5*(k/10)-10+3 by omega]; exact (h₂ (by omega)).2)
  rwa [Nat.mul_div_cancel' hm] at e

/-- Geometry on the middle row. The anchor is b and the moving centre
is b+90w. Here w is the trinary scale divided by three. -/
structure Layout (b y w : Nat) : Prop where
  large : 500 ≤ b
  aligned : 30 ∣ b
  pos : 0 < w
  axis : y = b+90*w
  half : ∀ m, b/2+35 ≤ m → m+5 ≤ b/2+300*w → 5 ∣ m → Pair m
  first : ¬ Z (b+80)
  second : ¬ Z (b+85)

def axis (H j : Nat) := (5*H+30)*3^(j+1)

theorem Hypotheses.layout (h : Hypotheses H) (j : Nat) :
    Layout (5*H*3^(j+1)) (axis H j) (3^j) := by
  have hp : 0 < 3^j := Nat.pow_pos (by decide)
  have hb := h.large
  have he := h.six
  have m : 500 ≤ 5*H*3^(j+1) :=
    Nat.le_trans (by omega : 500 ≤ 5*H) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  refine ⟨m,Nat.dvd_mul_right_of_dvd (by omega : 30 ∣ 5*H) _,hp,?_,?_,
    h.miss80 _,h.miss85 _⟩
  · unfold axis
    rw [Nat.add_mul,Nat.pow_succ]
    omega
  · intro n hl hu hd
    have hx : 5*H*3^(j+1)/2 = 5*(H/2)*3^(j+1) := by
      have hh : 5*H*3^(j+1) = 2*(5*(H/2)*3^(j+1)) := by
        rw [← Nat.mul_assoc 2,show 2*(5*(H/2)) = 5*H by omega]
      omega
    apply h.lower.regular (j := j+1) (by omega) _ hd
    rw [Nat.add_mul,Nat.pow_succ] at *
    omega

theorem Layout.quiet_right (h : Layout b y w) (hl : b+80 ≤ x) (hu : x ≤ y+5*w+5)
    (hd : 5 ∣ x) : ¬ Z x := by
  have hb := h.large
  have hp := h.pos
  have he := h.aligned
  have ha := h.axis
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = b+80
    · exact e ▸ h.first
    by_cases f : x = b+85
    · exact f ▸ h.second
    apply quiet (by omega) hd (ih (x-5) (by omega) (by omega) (by omega) (by omega))
      (ih (x-10) (by omega) (by omega) (by omega) (by omega))
    · exact h.half _ (by omega) (by omega) (by omega)
    · intro h₆
      exact h.half _ (by omega) (by omega) (by omega)

structure Front (y w : Nat) : Prop where
  large : 200 ≤ y
  aligned : 30 ∣ y
  pos : 0 < w
  before : Z (y-2)
  left : Z (y-1)
  center : ¬ Z y
  four : ¬ Z (y+4)
  ordinary : ∀ i, 1 ≤ i → i ≤ w → Pair (y+5*i)

private theorem Layout.near (h : Layout b y w)
    (hl : y/2 ≤ x+5) (hu : x ≤ y/2+5*w) (hd : 5 ∣ x) : Pair x := by
  have := h.pos
  have := h.axis
  exact h.half _ (by omega) (by omega) hd

private theorem Layout.run (h : Layout b y w) (hd : 30 ∣ y)
    (prior : ∀ i, 1 ≤ i → 3*i ≤ w+1 → Pair (y/3+5*i))
    (one : Pair (y+5)) : ∀ i, 1 ≤ i → i ≤ w → Pair (y+5*i) := by
  intro i hi ht
  have := h.large
  have := h.axis
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h₀ : i = 0
    · simpa [h₀] using one
    obtain ⟨z₂,z₃⟩ := ih (by omega) (by omega)
    constructor
    · rw [show y+5*(i+1)+2 = y+5*i+2+(2+3) by omega]
      apply (real_step (by decide : 0 < 2) (by decide : 2 < 3) z₂).2.2.mpr
      intro g
      rcases gate_cases g with ⟨he,hz⟩ | ⟨he,hz⟩
      · have p := h.near (x := y/2+5*((i+1)/2)) (by omega) (by omega) (by omega)
        apply p.right
        rwa [show y/2+5*((i+1)/2)+1 = (y+5*i+2+(2+3))/2 by omega]
      · have p := prior ((i+2)/3) (by omega) (by omega)
        apply p.left (by omega)
        rwa [show y/3+5*((i+2)/3)-1 = (y+5*i+2+(2+3))/3 by omega]
    · rw [show y+5*(i+1)+3 = y+5*i+3+(2+3) by omega]
      apply (real_step (by decide : 0 < 2) (by decide : 2 < 3) z₃).2.2.mpr
      intro g
      rcases gate_cases g with ⟨he,hz⟩ | ⟨he,hz⟩
      · have p := h.near (x := y/2+5*((i+2)/2)) (by omega) (by omega) (by omega)
        apply p.left (by omega)
        rwa [show y/2+5*((i+2)/2)-1 = (y+5*i+3+(2+3))/2 by omega]
      · have p := prior ((i+1)/3) (by omega) (by omega)
        apply p.right
        rwa [show y/3+5*((i+1)/3)+1 = (y+5*i+3+(2+3))/3 by omega]

/-- Two ordinary positions in the lower row control the left side.
The previous level of the middle row supplies its own exact third. -/
theorem Layout.front (h : Layout b y w) (l : Z (y/3-1))
    (prior : ∀ i, 1 ≤ i → 3*i ≤ w+1 → Pair (y/3+5*i)) : Front y w := by
  have := h.large
  have := h.axis
  have := h.aligned
  have := h.pos
  have hd : 30 ∣ y := by omega
  have hy : 200 ≤ y := by omega
  have pPrev := h.near (x := y/2-5) (by omega) (by omega) (by omega)
  have p₀ := h.near (x := y/2) (by omega) (by omega) (by omega)
  have p₁ := h.near (x := y/2+5) (by omega) (by omega) (by omega)
  have hz : Z (y/2-2) := by rw [show y/2-2 = y/2-5+3 by omega]; exact pPrev.2
  have le := next_left hy hd l hz
  have nz := h.quiet_right (x := y) (by omega) (by omega) (by omega)
  have four : ¬ Z (y+4) := no_double p₀.1 (by omega) (by omega)
  have before : Z (y-2) := by
    apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ y-2)).mpr
    refine ⟨h.quiet_right (by omega) (by omega) (by omega),
      no_double hz (by omega) (by omega),?_⟩
    intro g
    rcases gate_cases g with ⟨_,z⟩ | ⟨_,_⟩
    · apply p₀.left (by omega)
      rwa [show y/2-1 = (y-2)/2 by omega]
    omega
  have z₃ := after_three hy hd l le nz
  have z₇ : Z (y+7) := by
    apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ y+7)).mpr
    refine ⟨four,add_u_ne (by decide : 0 < 2) z₃,?_⟩
    intro g
    have := gate_dvd g
    omega
  have z₈ := after_eight hd z₃ (show ¬ Z (y/2+4) from p₁.left (by omega))
  exact ⟨hy,hd,h.pos,before,le,nz,four,h.run hd prior ⟨z₇,z₈⟩⟩

theorem axis_step (H j : Nat) : axis H (j+1) = 3*axis H j := by
  unfold axis
  rw [Nat.pow_succ _ (j+1)]
  ac_rfl

/-- The left marker survives forever. To its right the length of the
ordinary interval triples at each level. -/
theorem Hypotheses.front (h : Hypotheses H) (j : Nat) : Front (axis H j) (3^j) := by
  induction j with
  | zero =>
    apply (h.layout 0).front
    · rw [show axis H 0/3-1 = 5*H+29 by unfold axis; omega]
      exact h.at29
    · intro i hi hi'
      rw [Nat.pow_zero] at hi'
      omega
  | succ j ih =>
    apply (h.layout (j+1)).front
    · rw [axis_step, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      exact ih.left
    · intro i hi hi'
      rw [axis_step, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      rw [Nat.pow_succ] at hi'
      exact ih.ordinary i hi (by omega)

end IMark.Long.PairedSpread23
