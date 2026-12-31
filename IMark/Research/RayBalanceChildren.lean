import IMark.Research.RayBalanceRule

/-!
# A deficient parent cannot have three deficient children

For a deficient five-heap block at most one position is a zero. If all
four blocks were deficient, every exposed position in the child interval
would need a zero division follower. The halves can be used only at one
parity, and never simultaneously at distances four or six. The thirds
are controlled by the parent block and its next neighbour.
-/

namespace IMark.Long.RayBalance

open Tracks Density

variable {i j n : Nat}

theorem full_of_two {a : Nat} (hi : i < 5) (hj : j < i)
    (hx : value 2 3 (a+i) = 0) (hy : value 2 3 (a+j) = 0) : window 2 3 a = 2 := by
  have cap := (window_info (Or.inr ⟨rfl,rfl⟩ : Row 2 3) a).1
  have h₁ := mark_iff.mpr hx
  have h₂ := mark_iff.mpr hy
  simp only [window,count,total,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at cap ⊢
  have hi' : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
    (try simp only [Nat.add_zero] at *) <;> omega

set_option maxHeartbeats 2000000 in
private theorem forbidden (P X H : Nat → Prop) (e : Prop)
    (p₂₃ : P 2 → P 3 → False)
    (p₃₄ : P 3 → P 4 → False) (p₂₅ : P 2 → P 5 → False)
    (pair : ∀ r i j, r < 3 → i < 5 → j < i → X (5*r+i) → X (5*r+j) → False)
    (exposed : ∀ i, 3 ≤ i → i ≤ 14 →
      X i ∨ X (i-2) ∨ X (i-3) ∨ H i ∨ (i%3 = 1 ∧ P (i/3+1)))
    (parity : ∀ i, H i → if i%2 = 0 then e else ¬ e)
    (different : ∀ i d, d = 4 ∨ d = 6 → H i → H (i+d) → False) : False := by
  have a010 : X 1 → X 0 → False := pair 0 1 0 (by decide) (by decide) (by decide)
  have a020 : X 2 → X 0 → False := pair 0 2 0 (by decide) (by decide) (by decide)
  have a021 : X 2 → X 1 → False := pair 0 2 1 (by decide) (by decide) (by decide)
  have a030 : X 3 → X 0 → False := pair 0 3 0 (by decide) (by decide) (by decide)
  have a031 : X 3 → X 1 → False := pair 0 3 1 (by decide) (by decide) (by decide)
  have a032 : X 3 → X 2 → False := pair 0 3 2 (by decide) (by decide) (by decide)
  have a040 : X 4 → X 0 → False := pair 0 4 0 (by decide) (by decide) (by decide)
  have a041 : X 4 → X 1 → False := pair 0 4 1 (by decide) (by decide) (by decide)
  have a042 : X 4 → X 2 → False := pair 0 4 2 (by decide) (by decide) (by decide)
  have a043 : X 4 → X 3 → False := pair 0 4 3 (by decide) (by decide) (by decide)
  have a110 : X 6 → X 5 → False := pair 1 1 0 (by decide) (by decide) (by decide)
  have a120 : X 7 → X 5 → False := pair 1 2 0 (by decide) (by decide) (by decide)
  have a121 : X 7 → X 6 → False := pair 1 2 1 (by decide) (by decide) (by decide)
  have a130 : X 8 → X 5 → False := pair 1 3 0 (by decide) (by decide) (by decide)
  have a131 : X 8 → X 6 → False := pair 1 3 1 (by decide) (by decide) (by decide)
  have a132 : X 8 → X 7 → False := pair 1 3 2 (by decide) (by decide) (by decide)
  have a140 : X 9 → X 5 → False := pair 1 4 0 (by decide) (by decide) (by decide)
  have a141 : X 9 → X 6 → False := pair 1 4 1 (by decide) (by decide) (by decide)
  have a142 : X 9 → X 7 → False := pair 1 4 2 (by decide) (by decide) (by decide)
  have a143 : X 9 → X 8 → False := pair 1 4 3 (by decide) (by decide) (by decide)
  have a210 : X 11 → X 10 → False := pair 2 1 0 (by decide) (by decide) (by decide)
  have a220 : X 12 → X 10 → False := pair 2 2 0 (by decide) (by decide) (by decide)
  have a221 : X 12 → X 11 → False := pair 2 2 1 (by decide) (by decide) (by decide)
  have a230 : X 13 → X 10 → False := pair 2 3 0 (by decide) (by decide) (by decide)
  have a231 : X 13 → X 11 → False := pair 2 3 1 (by decide) (by decide) (by decide)
  have a232 : X 13 → X 12 → False := pair 2 3 2 (by decide) (by decide) (by decide)
  have a240 : X 14 → X 10 → False := pair 2 4 0 (by decide) (by decide) (by decide)
  have a241 : X 14 → X 11 → False := pair 2 4 1 (by decide) (by decide) (by decide)
  have a242 : X 14 → X 12 → False := pair 2 4 2 (by decide) (by decide) (by decide)
  have a243 : X 14 → X 13 → False := pair 2 4 3 (by decide) (by decide) (by decide)
  have b3 : X 3 ∨ X 1 ∨ X 0 ∨ H 3 := by
    simpa using exposed 3 (by decide) (by decide)
  have c3 : H 3 → ¬e := by simpa using parity 3
  have b4 : X 4 ∨ X 2 ∨ X 1 ∨ H 4 ∨ P 2 := by
    simpa using exposed 4 (by decide) (by decide)
  have c4 : H 4 → e := by simpa using parity 4
  have b5 : X 5 ∨ X 3 ∨ X 2 ∨ H 5 := by
    simpa using exposed 5 (by decide) (by decide)
  have c5 : H 5 → ¬e := by simpa using parity 5
  have b6 : X 6 ∨ X 4 ∨ X 3 ∨ H 6 := by
    simpa using exposed 6 (by decide) (by decide)
  have c6 : H 6 → e := by simpa using parity 6
  have b7 : X 7 ∨ X 5 ∨ X 4 ∨ H 7 ∨ P 3 := by
    simpa using exposed 7 (by decide) (by decide)
  have c7 : H 7 → ¬e := by simpa using parity 7
  have f7_4 : H 3 → H 7 → False := different 3 4 (by decide)
  have b8 : X 8 ∨ X 6 ∨ X 5 ∨ H 8 := by
    simpa using exposed 8 (by decide) (by decide)
  have c8 : H 8 → e := by simpa using parity 8
  have f8_4 : H 4 → H 8 → False := different 4 4 (by decide)
  have b9 : X 9 ∨ X 7 ∨ X 6 ∨ H 9 := by
    simpa using exposed 9 (by decide) (by decide)
  have c9 : H 9 → ¬e := by simpa using parity 9
  have f9_4 : H 5 → H 9 → False := different 5 4 (by decide)
  have f9_6 : H 3 → H 9 → False := different 3 6 (by decide)
  have b10 : X 10 ∨ X 8 ∨ X 7 ∨ H 10 ∨ P 4 := by
    simpa using exposed 10 (by decide) (by decide)
  have c10 : H 10 → e := by simpa using parity 10
  have f10_4 : H 6 → H 10 → False := different 6 4 (by decide)
  have f10_6 : H 4 → H 10 → False := different 4 6 (by decide)
  have b11 : X 11 ∨ X 9 ∨ X 8 ∨ H 11 := by
    simpa using exposed 11 (by decide) (by decide)
  have c11 : H 11 → ¬e := by simpa using parity 11
  have f11_4 : H 7 → H 11 → False := different 7 4 (by decide)
  have f11_6 : H 5 → H 11 → False := different 5 6 (by decide)
  have b12 : X 12 ∨ X 10 ∨ X 9 ∨ H 12 := by
    simpa using exposed 12 (by decide) (by decide)
  have c12 : H 12 → e := by simpa using parity 12
  have f12_4 : H 8 → H 12 → False := different 8 4 (by decide)
  have f12_6 : H 6 → H 12 → False := different 6 6 (by decide)
  have b13 : X 13 ∨ X 11 ∨ X 10 ∨ H 13 ∨ P 5 := by
    simpa using exposed 13 (by decide) (by decide)
  have c13 : H 13 → ¬e := by simpa using parity 13
  have f13_4 : H 9 → H 13 → False := different 9 4 (by decide)
  have f13_6 : H 7 → H 13 → False := different 7 6 (by decide)
  have b14 : X 14 ∨ X 12 ∨ X 11 ∨ H 14 := by
    simpa using exposed 14 (by decide) (by decide)
  have c14 : H 14 → e := by simpa using parity 14
  have f14_4 : H 10 → H 14 → False := different 10 4 (by decide)
  have f14_6 : H 8 → H 14 → False := different 8 6 (by decide)
  clear pair exposed parity different
  by_cases he : e <;> grind

/-- Three deficient children force a specific pair of adjacent
zeros in the parent. In either case the heap `5*n+2` is a zero. -/
theorem triple_deficit (hn : 1 ≤ n) (h : ∀ j, j < 3 → hits (3*n+j) ≠ 2) :
    value 2 3 (5*n+2) = 0 ∧ (value 2 3 (5*n+1) = 0 ∨ value 2 3 (5*n+3) = 0) := by
  apply Classical.byContradiction
  intro no
  let a := 5*n-1
  let b := 15*n-1
  let P := fun i => value 2 3 (a+i) = 0
  let X := fun i => value 2 3 (b+i) = 0
  let H := fun i => 2 ∣ b+i ∧ value 2 3 ((b+i)/2) = 0
  apply forbidden P X H (b%2 = 0)
  · intro h₂ h₃
    rw [show 5*n+2 = a+3 by unfold a; omega, show 5*n+1 = a+2 by unfold a; omega] at no
    exact no ⟨h₃,Or.inl h₂⟩
  · intro h₃ h₄
    rw [show 5*n+2 = a+3 by unfold a; omega, show 5*n+3 = a+4 by unfold a; omega] at no
    exact no ⟨h₃,Or.inr h₄⟩
  · intro h₂ h₅
    exact add_v_ne (by decide) (show value 2 3 (a+2) = 0 from h₂) h₅
  · intro r i j hr hi hj hx hy
    have eq (t) : b+(5*r+t) = 5*(3*n+r)-1+t := by unfold b; omega
    unfold X at hx hy
    rw [eq] at hx hy
    exact h r hr (full_of_two hi hj hx hy)
  · intro i hi _
    by_cases h : X i
    · exact Or.inl h
    right
    by_cases h₂ : X (i-2)
    · exact Or.inl h₂
    right
    by_cases h₃ : X (i-3)
    · exact Or.inl h₃
    right
    have hg := gate_of_ne (by decide : 0 < 2) (by decide : 2 < 3) (by unfold b; omega : 3 ≤ b+i) h
      (by rw [show b+i-3 = b+(i-3) by omega]; exact h₃)
      (by rw [show b+i-2 = b+(i-2) by omega]; exact h₂)
    rcases gate_cases hg with hd|⟨hd,hz⟩
    · exact Or.inl hd
    right
    unfold b at hd
    refine ⟨by omega,?_⟩
    unfold P
    rwa [show a+(i/3+1) = (b+i)/3 by unfold a b; omega]
  · intro i h
    have := h.1
    split <;> omega
  · intro i d hd h₁ h₂
    have hz : value 2 3 ((b+i)/2) = 0 := h₁.2
    rcases hd with rfl | rfl
    · apply add_u_ne (by decide) hz
      rw [show (b+i)/2+2 = (b+(i+4))/2 by omega]
      exact h₂.2
    · apply add_v_ne (by decide) hz
      rw [show (b+i)/2+3 = (b+(i+6))/2 by omega]
      exact h₂.2

/-- Among a five-heap parent block and its three child blocks, at
least one attains the maximum number of losing positions. -/
theorem full_relative (hn : 1 ≤ n) :
    hits n = 2 ∨ ∃ j, j < 3 ∧ hits (3*n+j) = 2 := by
  by_cases child : ∃ j, j < 3 ∧ hits (3*n+j) = 2
  · exact Or.inr child
  left
  obtain ⟨h₂,h₁|h₃⟩ := triple_deficit hn (fun j hj he => child ⟨j,hj,he⟩)
  · apply full_of_two (by decide : 3 < 5) (by decide : 2 < 3)
    · rwa [show 5*n-1+3 = 5*n+2 by omega]
    · rwa [show 5*n-1+2 = 5*n+1 by omega]
  · apply full_of_two (by decide : 4 < 5) (by decide : 3 < 4)
    · rwa [show 5*n-1+4 = 5*n+3 by omega]
    · rwa [show 5*n-1+3 = 5*n+2 by omega]

end IMark.Long.RayBalance
