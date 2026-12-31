import IMark.Research.SevenSound

/-!
# Sharp upper bounds for the three subtraction pairs of sum seven

Each proof uses two possible starting phases for the pair certificate.
For the pair (2,5), two division letters are linked: at least one of
their exact thirds has value one. The alternatives are checked separately.
-/

namespace IMark.Long.Seven

open Pairs

variable {x m a b r s d e c : Nat}

private theorem residues25 : ∀ r : Fin 42,
    ((r.val%7 = 2 ∨ r.val%7 = 5) → 0 ∉ band 2 r.val) ∧
    ((r.val%7 = 0 ∨ r.val%7 = 3 ∨ r.val%7 = 4) → 1 ∉ band 2 r.val) := by
  decide +kernel

private theorem restricted25 (hm : 10 ≤ m) :
    ((m%7 = 2 ∨ m%7 = 5) → value 2 5 m ≠ 0) ∧
    ((m%7 = 0 ∨ m%7 = 3 ∨ m%7 = 4) → value 2 5 m ≠ 1) := by
  have hz : value 2 5 m ∈ band 2 m := value_mem (u := 2) (by decide) (by decide) hm
  have ht := residues25 ⟨m%42, by omega⟩
  simp only [show m%42%7 = m%7 by omega, band, Nat.mod_mod] at ht hz
  exact ⟨fun h he => ht.1 h (he ▸ hz), fun h he => ht.2 h (he ▸ hz)⟩

private theorem half_one (hm : 30 ≤ m) (hr : m%7 = 2 ∨ m%7 = 5)
    (h : value 2 5 m ≠ 1) : value 2 5 (m/2) = 1 := by
  have hn := (restricted25 (m := m) (by omega)).1 hr
  have hlt : 1 < value 2 5 m := by omega
  rw [real_follows (by decide : 0 < 2) (by decide : 2 < 5) 0 m (by omega)] at hlt
  rcases List.mem_cons.mp (mem_of_lt_mex hlt) with h₅ | h'
  · exact False.elim ((restricted25 (m := m-5) (by omega)).2 (by omega) h₅.symm)
  rcases List.mem_cons.mp h' with h₂ | hd
  · exact False.elim ((restricted25 (m := m-2) (by omega)).2 (by omega) h₂.symm)
  obtain ⟨q, hq, hz⟩ := List.mem_map.mp hd
  obtain ⟨d, hmem, _, _, hdvd, rfl⟩ := mem_divisions.mp hq
  simp at hmem
  rcases hmem with rfl | rfl
  · exact hz
  · exact False.elim ((restricted25 (m := m/3) (by omega)).2 (by omega) hz)

/-- The two halves differ by a legal subtraction, so they cannot both
be one. At least one original heap must then have value one. -/
theorem linked25 (hr : x%14 = 12) : value 2 5 x = 1 ∨ value 2 5 (x+4) = 1 := by
  by_cases hl : x < 30
  · have hc : x = 12 ∨ x = 26 := by omega
    rcases hc with rfl | rfl
    · exact Or.inl early25.1
    · exact Or.inr early25.2
  by_cases hx : value 2 5 x = 1
  · exact Or.inl hx
  by_cases hy : value 2 5 (x+4) = 1
  · exact Or.inr hy
  have h₁ := half_one (by omega) (by omega) hx
  have h₂ := half_one (by omega) (by omega) hy
  have he := value_eq 2 5 ((x+4)/2)
  have hn := mex_not_mem ((moves 2 5 ((x+4)/2)).map (value 2 5))
  rw [← he, h₂] at hn
  exfalso
  apply hn
  refine List.mem_map.mpr ⟨x/2, ?_, h₁⟩
  simp [moves, IMark.moves, show 5 ≤ (x+4)/2 by omega, show 2 ≤ (x+4)/2 by omega,
    show (x+4)/2-2 = x/2 by omega]

private theorem special25 (hr : b%42 = 25) :
    1 ∈ divValues 2 5 (b+11) ∨ 1 ∈ divValues 2 5 (b+23) := by
  rcases linked25 (x := (b+11)/3) (by omega) with h | h
  · left
    exact List.mem_map.mpr ⟨_, mem_divisions.mpr
      ⟨3, by decide, by decide, by omega, by omega, rfl⟩, h⟩
  right
  rw [show (b+11)/3+4 = (b+23)/3 by omega] at h
  exact List.mem_map.mpr ⟨_, mem_divisions.mpr
    ⟨3, by decide, by decide, by omega, by omega, rfl⟩, h⟩

/-- Two phases suffice to place a checked common window before the target.
The start `b` is no earlier than the given seed start `a`. -/
private theorem schedule (hrs : r < s) (hs : s < 42)
    (h₀ : r+d ≤ c) (h₁ : s+e ≤ r+1+c) (h₂ : 42+r+d ≤ s+1+c) (a : Nat) :
    (∃ b, a ≤ b ∧ b%42 = r ∧ b+d ≤ a+c) ∨
    (∃ b, a ≤ b ∧ b%42 = s ∧ b+e ≤ a+c) := by
  by_cases hr : a%42 ≤ r
  · exact Or.inl ⟨42*(a/42)+r, by omega, by omega, by omega⟩
  by_cases h : a%42 ≤ s
  · exact Or.inr ⟨42*(a/42)+s, by omega, by omega, by omega⟩
  exact Or.inl ⟨42*(a/42)+42+r, by omega, by omega, by omega⟩

theorem upper16 : PaperBound 1 6 72 := by
  refine ⟨by decide, ?_⟩
  intro a f g hf hg m hm _
  rcases schedule (r := 4) (s := 21) (d := 42) (e := 56) (c := 72)
    (by decide) (by decide) (by decide) (by decide) (by decide) a with
    ⟨b, hb, hr, ht⟩ | ⟨b, hb, hr, ht⟩
  · exact tail (by decide) (by decide) check0 hb hr (fun _ _ => options16 (by omega))
      (Or.inl rfl) hf hg (by omega)
  · exact tail (by decide) (by decide) check1 hb hr (fun _ _ => options16 (by omega))
      (Or.inl rfl) hf hg (by omega)

theorem upper25 : PaperBound 2 5 62 := by
  refine ⟨by decide, ?_⟩
  intro a f g hf hg m hm _
  rcases schedule (r := 25) (s := 28) (d := 24) (e := 48) (c := 62)
    (by decide) (by decide) (by decide) (by decide) (by decide) a with
    ⟨b, hb, hr, ht⟩ | ⟨b, hb, hr, ht⟩
  · rcases special25 hr with h | h
    · exact tail (by decide) (by decide) check2 hb hr
        (fun _ _ => options_mem (by decide) (by decide) (by omega)) (Or.inr h) hf hg (by omega)
    · exact tail (by decide) (by decide) check3 hb hr
        (fun _ _ => options_mem (by decide) (by decide) (by omega)) (Or.inr h) hf hg (by omega)
  exact tail (by decide) (by decide) check4 hb hr
    (fun _ _ => options_mem (by decide) (by decide) (by omega)) (Or.inl rfl) hf hg (by omega)

theorem upper34 : PaperBound 3 4 56 := by
  refine ⟨by decide, ?_⟩
  intro a f g hf hg m hm _
  rcases schedule (r := 35) (s := 40) (d := 20) (e := 49) (c := 56)
    (by decide) (by decide) (by decide) (by decide) (by decide) a with
    ⟨b, hb, hr, ht⟩ | ⟨b, hb, hr, ht⟩
  · exact tail (by decide) (by decide) check5 hb hr
      (fun _ _ => options_mem (by decide) (by decide) (by omega)) (Or.inl rfl) hf hg (by omega)
  exact tail (by decide) (by decide) check6 hb hr
    (fun _ _ => options_mem (by decide) (by decide) (by omega)) (Or.inl rfl) hf hg (by omega)

end IMark.Long.Seven
