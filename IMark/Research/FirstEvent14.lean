import IMark.Research.Tracks

/-!
# A first central zero in the {1,4} game

A centre at 5k may follow four nonzero centres only if its half-scale
row has an exception at the matching index, provided the four local
background rules below hold. No hypothesis is made on the third-scale
row. Two of its zeros cannot differ by one or four.
-/

namespace IMark.Long.FirstEvent14

open Tracks

/-- Conditions on four consecutive indices of the half-scale row. -/
structure Window (k : Nat) : Prop where
  mirror : ∀ m, k/2 ≤ m+2 → m ≤ k/2+1 → value 1 4 (5*m+2) ≠ 0
  triple : ∀ m, k/2 ≤ m+2 → m ≤ k/2+1 → value 1 4 (5*m-2) = 0 → 3 ∣ m
  left : ∀ m, k/2 ≤ m+2 → m ≤ k/2+1 →
    value 1 4 (5*m-2) ≠ 0 → value 1 4 (5*(m+1)-2) ≠ 0 → value 1 4 (5*m-1) = 0
  right : ∀ m, k/2 ≤ m+2 → m ≤ k/2+1 → ¬ 3 ∣ m+1 → value 1 4 (5*m+1) = 0

private abbrev Z (n : Nat) := value 1 4 n = 0
private abbrev hit (d n : Nat) := d ∣ n ∧ Z (n/d)

variable {k x m n r : Nat}

private theorem clash (ha : Z m) (h : m+1 = n ∨ m+4 = n) : ¬ Z n := by
  rcases h with rfl | rfl
  · exact add_u_ne (by decide) ha
  · exact add_v_ne (by decide) ha

private theorem clash3 (ha : hit 3 m) (h : m+3 = n ∨ m+12 = n) : ¬ hit 3 n := by
  intro hb
  exact clash ha.2 (n := n/3) (by omega) hb.2

private theorem below (h : hit 2 n) (hn : 0 < n) : ¬ Z n := by
  intro hz
  exact quotient_ne (Or.inl rfl) (by omega : 0 < n/2)
    (by rwa [show 2*(n/2) = n by have := h.1; omega]) h.2

private theorem resolve (hn : 4 ≤ n) (hz : ¬ Z n) (h₁ : ¬ Z (n-4))
    (h₂ : ¬ hit 2 n) : Z (n-1) ∨ hit 3 n := by
  by_cases ht : Z (n-1)
  · exact Or.inl ht
  exact Or.inr ((gate_cases (gate_of_ne (by decide) (by decide) hn hz h₁ ht)).resolve_left h₂)

private theorem resolve' (hn : 4 ≤ n) (hz : ¬ Z n) (h₁ : ¬ Z (n-1))
    (h₂ : ¬ hit 2 n) : Z (n-4) ∨ hit 3 n := by
  by_cases ht : Z (n-4)
  · exact Or.inl ht
  exact Or.inr ((gate_cases (gate_of_ne (by decide) (by decide) hn hz ht h₁)).resolve_left h₂)

/-- A missing left neighbour has to be accounted for by the next
position to its left or by an exact third. -/
private theorem back (hn : 40 ≤ k) (h : Window k)
    (hr : r ≤ 16) (hm : r%5 = 1) (hz : ¬ Z (5*k-r))
    (hp : ¬ Z (5*k-(r+4))) : Z (5*k-(r+1)) ∨ hit 3 (5*k-r) := by
  rw [← Nat.sub_sub] at hp ⊢
  apply resolve (by omega) hz hp
  rintro ⟨hd,he⟩
  apply h.mirror ((5*k-r)/10) (by omega) (by omega)
  rwa [show 5*((5*k-r)/10)+2 = (5*k-r)/2 by omega]

private theorem right_hit (hn : 40 ≤ k) (h : Window k)
    (hd : 2 ∣ 5*k-r) (hr : r = 8 ∨ r = 13) (hm : ¬ 3 ∣ 5*k-r+8) :
    hit 2 (5*k-r) := by
  refine ⟨hd,?_⟩
  let m := (5*k-r)/10
  rw [show (5*k-r)/2 = 5*m+1 by unfold m; omega]
  apply h.right <;> unfold m <;> omega

private theorem nine (hn : 40 ≤ k) (h : Window k)
    (hd : ¬ 2 ∣ k) (hm : ¬ 3 ∣ k-1) (hp : ¬ Z (5*k-10))
    (h₃ : ¬ hit 3 (5*k-9)) : Z (5*k-9) := by
  apply Classical.byContradiction
  intro hz
  have h₂ : ¬ hit 2 (5*k-9) := by
    rintro ⟨_,he⟩
    have ht := h.triple ((k-1)/2) (by omega) (by omega)
      (by rwa [show 5*((k-1)/2)-2 = (5*k-9)/2 by omega])
    omega
  have hh := (resolve' (by omega) hz hp h₂).resolve_right h₃
  exact below (right_hit hn h (r := 13) (by omega) (by omega) (by omega)) (by omega) hh

/-- Two neighbouring missing left flanks force a common exception.
The alternative would need two multiples of three two steps apart. -/
private theorem two_left (hn : 40 ≤ k) (h : Window k)
    (ha : Z (2*(5*(k/2)-1))) (hb : Z (2*(5*(k/2-1)-1))) :
    Z (5*(k/2)-2) := by
  apply Classical.byContradiction
  intro he
  have ht : Z (5*(k/2+1)-2) := by
    apply Classical.byContradiction
    intro ht
    exact quotient_ne (Or.inl rfl) (by omega : 0 < 5*(k/2)-1) ha
      (h.left _ (by omega) (by omega) he ht)
  have hs : Z (5*(k/2-1)-2) := by
    apply Classical.byContradiction
    intro hs
    exact quotient_ne (Or.inl rfl) (by omega : 0 < 5*(k/2-1)-1) hb
      (h.left _ (by omega) (by omega) hs (by rwa [Nat.sub_add_cancel (by omega)]))
  have := h.triple _ (by omega) (by omega) ht
  have := h.triple _ (by omega) (by omega) hs
  omega

/-- A new central run is locked to an exact exception on the half row. -/
theorem first (hn : 40 ≤ k) (h : Window k)
    (hp : ∀ j, 1 ≤ j → j ≤ 4 → value 1 4 (5*(k-j)) ≠ 0)
    (hz : value 1 4 (5*k) = 0) :
    k%2 = 0 ∧ value 1 4 (5*(k/2)-2) = 0 := by
  apply Classical.byContradiction
  intro no
  have prev (j : Nat) (hj : 1 ≤ j) (ht : j ≤ 4) : ¬ Z (5*k-5*j) := by
    rw [← Nat.mul_sub]
    exact hp j hj ht
  have p₅ := prev 1 (by decide) (by decide)
  have p₁₀ := prev 2 (by decide) (by decide)
  have p₁₅ := prev 3 (by decide) (by decide)
  have p₂₀ := prev 4 (by decide) (by decide)
  have a := back hn h (r := 1) (by decide) (by decide)
    (sub_u_ne (by decide) (by omega) hz) p₅
  have b : Z (5*k-8) ∨ hit 3 (5*k-4) := by
    apply resolve' (by omega) (sub_v_ne (by decide) (by omega) hz) p₅
    rintro ⟨hd,he⟩
    exact no ⟨by omega,by rwa [show 5*(k/2)-2 = (5*k-4)/2 by omega]⟩
  have step₆ (h₂ : Z (5*k-2)) : Z (5*k-7) ∨ hit 3 (5*k-6) :=
    back hn h (r := 6) (by decide) (by decide)
      (sub_v_ne (m := 5*k-2) (by decide) (by omega) h₂) p₁₀
  by_cases h₁ : (5*k)%3 = 1
  · have n₈ : ¬ Z (5*k-8) := by
      by_cases e : 2 ∣ k
      · exact below (right_hit hn h (by omega) (by omega) (by omega)) (by omega)
      exact clash (nine hn h e (by omega) p₁₀ (fun t => by have := t.1; omega)) (by omega)
    have d₄ := b.resolve_left n₈
    have z₂ := a.resolve_right (clash3 d₄ (by omega))
    have z₇ := (step₆ z₂).resolve_right (fun t => by have := t.1; omega)
    have z₁₂ := (back hn h (r := 11) (by decide) (by decide)
      (sub_v_ne (m := 5*k-7) (by decide) (by omega) z₇) p₁₅).resolve_right
      (fun t => by have := t.1; omega)
    have z₁₇ := (back hn h (r := 16) (by decide) (by decide)
      (sub_v_ne (m := 5*k-12) (by decide) (by omega) z₁₂) p₂₀).resolve_right
      (fun t => clash3 t (by omega) d₄)
    by_cases e : 2 ∣ k
    · exact no ⟨by omega,two_left hn h
        (by rwa [show 2*(5*(k/2)-1) = 5*k-2 by omega])
        (by rwa [show 2*(5*(k/2-1)-1) = 5*k-12 by omega])⟩
    have ht := h.triple (k/2) (by omega) (by omega) (two_left hn h
      (by rwa [show 2*(5*(k/2)-1) = 5*k-7 by omega])
      (by rwa [show 2*(5*(k/2-1)-1) = 5*k-17 by omega]))
    omega
  have z₂ := a.resolve_right (fun t => by have := t.1; omega)
  have z₈ := b.resolve_right (fun t => by have := t.1; omega)
  have d₆ := (step₆ z₂).resolve_left (clash z₈ (by omega))
  have hm := d₆.1
  by_cases e : 2 ∣ k
  · have h₂ := h.left (k/2) (by omega) (by omega) (fun he => no ⟨by omega,he⟩)
      (fun he => by have := h.triple _ (by omega) (by omega) he; omega)
    exact quotient_ne (Or.inl rfl) (by omega : 0 < 5*(k/2)-1)
      (by rwa [show 2*(5*(k/2)-1) = 5*k-2 by omega]) h₂
  exact clash (nine hn h e (by omega) p₁₀ (fun t => clash3 t (by omega) d₆)) (by omega) z₈

end IMark.Long.FirstEvent14
