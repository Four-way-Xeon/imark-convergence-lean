import IMark.Research.RaySupport

/-!
# Threefold counts away from the first three residues modulo nine

Block n consists of the five heaps from 5n−1 to 5n+3. If pointwise
convergence fails and n is sufficiently large with n mod 9 at least
three, the first two child blocks are full. The last child is also
full unless n mod 9 is eight. In that case each of the two ordinary
zeros that occurs in the parent occurs in the last child too.
-/

namespace IMark.Long.RayBalance

open Density Waves23 Tracks

variable {b n : Nat}

/-- The number of losing heaps in a single five-heap block. -/
def hits (n : Nat) := window 2 3 (5*n-1)

/-- The number of losing heaps in the half-open interval
`[5*n-1,15*n-1)`, for positive `n`. -/
def zeros (n : Nat) := count 2 3 (5*n-1) (10*n)

def Rule (n : Nat) : Prop :=
  3 ≤ n%9 → hits n = 2 → ∀ j, j < 3 → hits (3*n+j) = 2

theorem cap (n : Nat) : hits n ≤ 2 :=
  (window_info (Or.inr ⟨rfl,rfl⟩ : Row 2 3) (5*n-1)).1

theorem slide (hn : 1 ≤ n) :
    zeros (n+1) + hits n = zeros n + hits (3*n) + hits (3*n+1) + hits (3*n+2) := by
  let f := mark 2 3
  have h₀ := total_add f (5*n-1) (10*n) 15
  have h₁ := total_add f (5*n-1) 5 (10*(n+1))
  rw [show 10*n+15 = 5+10*(n+1) by omega, h₁, show 5*n-1+5 = 5*(n+1)-1 by omega,
    show 5*n-1+10*n = 5*(3*n)-1 by omega, show 15 = 5+10 by decide,
    total_add f (5*(3*n)-1) 5 10, show 5*(3*n)-1+5 = 5*(3*n+1)-1 by omega,
    total_add f (5*(3*n+1)-1) 5 5, show 5*(3*n+1)-1+5 = 5*(3*n+2)-1 by omega] at h₀
  unfold zeros hits window count
  unfold f at h₀
  omega

/-- The local implication checked by the certificate only uses the
growth test when the parent is already full. -/
theorem rule_of_growth (hn : 1 ≤ n)
    (hg : 3 ≤ n%9 → hits n = 2 → zeros n + 4 ≤ zeros (n+1)) : Rule n := by
  intro hr hp j hj
  have := hg hr hp
  have := slide hn
  have := cap (3*n)
  have := cap (3*n+1)
  have := cap (3*n+2)
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · rw [Nat.add_zero]
    omega
  · omega
  · omega

private theorem left_mod (h : Rays.Law b) (hn : 6*b ≤ n) (hl : L (5*n)) :
    n%9 = 0 ∨ n%9 = 1 := by
  have he : Rays.event (n/2) := by
    by_cases hd : 2 ∣ n
    · unfold Rays.event
      rwa [show 10*(n/2) = 5*n by omega]
    apply ((h.odd (n/2) (by omega)).mp _).1
    rwa [show 10*(n/2)+5 = 5*n by omega]
  obtain ⟨d₁,h₁⟩ := (h.even _ (by omega)).mp he
  have d₂ := ((h.even _ (by omega)).mp h₁).1
  omega

private theorem right_mod (h : Rays.Law b) (hn : 12*b ≤ n) (hr : R (5*n)) :
    n%9 = 0 ∨ n%9 = 2 := by
  obtain ⟨hd,hl⟩ := (h.right n (by omega)).mp hr
  have := left_mod h (by omega) hl
  omega

private theorem third_left (h : Rays.Law b) (hn : 6*b ≤ n)
    (hl : L (5*(3*n))) : L (5*n) := by
  have := left_mod h (by omega) hl
  by_cases hd : 2 ∣ n
  · have he : Rays.event (3*n/2) := by
      unfold Rays.event
      rwa [show 10*(3*n/2) = 5*(3*n) by omega]
    have hh := ((h.even _ (by omega)).mp he).2
    unfold Rays.event at hh
    rwa [show 10*(3*n/2/3) = 5*n by omega] at hh
  have he : Rays.event (3*n/2) := by
    apply ((h.odd (3*n/2) (by omega)).mp _).1
    rwa [show 10*(3*n/2)+5 = 5*(3*n) by omega]
  have := ((h.even _ (by omega)).mp he).1
  omega

private theorem eight (h : Rays.Law b) (hn : 24*b ≤ n) (hr : n%9 = 8) :
    hits n = mark 2 3 (5*n+2) + mark 2 3 (5*n+3) ∧
    (value 2 3 (5*n+2) = 0 ↔ ¬ L (5*((n+1)/3))) ∧
    (value 2 3 (5*n+3) = 0 ↔ (¬ 2 ∣ n → ¬ L (5*((n+1)/2)))) := by
  have hb := h.pos
  have hl : ¬ L (5*n) := fun he => by have := left_mod h (by omega) he; omega
  have ht : ¬ R (5*n) := fun he => by have := right_mod h (by omega) he; omega
  refine ⟨?_,?_,?_⟩
  · unfold L Grid.leftBit at hl
    unfold R at ht
    simp [hits, window, count, total, mark, show 5*n-1+1 = 5*n by omega,
      hl, ht, h.center n (by omega), Nat.add_assoc]
  · have h₂ : 2 ∣ n → ¬ R (5*(n/2)) := fun hd he => by
      have := right_mod h (by omega) he
      omega
    rw [h.two _ (by omega)]
    exact ⟨fun he => he.2.2 (by omega),fun he => ⟨hl,h₂,fun _ => he⟩⟩
  · rw [h.three _ (by omega)]
    exact ⟨fun he => he.2.1,fun he => ⟨ht,he,fun hd => by omega⟩⟩

private theorem mark_le {x y : Nat}
    (he : value 2 3 x = 0 → value 2 3 y = 0) : mark 2 3 x ≤ mark 2 3 y := by
  by_cases hx : value 2 3 x = 0
  · simp [mark,hx,he hx]
  simp [mark,hx]

private theorem last_child (h : Rays.Law b) (hn : 108*b ≤ n) (hr : n%9 = 8) :
    hits n ≤ hits (3*n+2) := by
  obtain ⟨e,h₂,h₃⟩ := eight h (by omega) hr
  obtain ⟨e',h₂',h₃'⟩ := eight h (by omega : 24*b ≤ 3*n+2) (by omega)
  rw [e,e']
  apply Nat.add_le_add
  · apply mark_le
    intro hz
    apply h₂'.mpr
    intro hl
    rw [show (3*n+2+1)/3 = 3*((n+1)/3) by omega] at hl
    exact h₂.mp hz (third_left h (by omega) hl)
  · apply mark_le
    intro hz
    apply h₃'.mpr
    intro hd hl
    rw [show (3*n+2+1)/2 = 3*((n+1)/2) by omega] at hl
    exact h₃.mp hz (by omega) (third_left h (by omega) hl)

/-- The exact lower increment of four follows from the conditional
tail law, including the boundary case n ≡ 8 modulo 9. -/
theorem growth (h : Rays.Law b) (hn : 108*b ≤ n) (hr : 3 ≤ n%9) :
    zeros n + 4 ≤ zeros (n+1) := by
  have hb := h.pos
  have hw := RaySupport.supported_of_law h
  have h₀ : hits (3*n) = 2 := hw _ (by omega) (by unfold RaySupport.Special; omega)
  have h₁ : hits (3*n+1) = 2 := hw _ (by omega) (by unfold RaySupport.Special; omega)
  have h₂ : hits n ≤ hits (3*n+2) := by
    by_cases hh : n%9 = 8
    · exact last_child h hn hh
    have he : hits (3*n+2) = 2 := hw _ (by omega) (by unfold RaySupport.Special; omega)
    rw [he]
    exact cap n
  have := slide (by omega : 1 ≤ n)
  omega

end IMark.Long.RayBalance
