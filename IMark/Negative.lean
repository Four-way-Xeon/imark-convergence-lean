import IMark.LongGame
import IMark.Classification
import IMark.Certificate

/-!
# The two known negative rows of Table 1

These formalize the non-convergence examples of Nivasch and Rubinstein
(§5, in particular Lemma 11 of arXiv:2503.23196v1). For the second
example we fix the start at 24 and the legal seed (0,1,2).
-/

namespace IMark

theorem no2_24 (c : Nat) : ¬ PaperBound 2 [2, 4] c := by
  apply no_coprime_no_convergence (by decide)
  intro d hd
  simp at hd
  rcases hd with rfl | rfl <;> decide

namespace Long

private abbrev G := value 1 3

private theorem real_pattern {m : Nat} (hm : 6 ≤ m) :
    (2 ∣ m → G m ≠ 0) ∧ (¬ 2 ∣ m → ¬ 3 ∣ m → G m = 0) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 9
    · have cases_m : m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases cases_m with rfl | rfl | rfl <;> decide +kernel
    have h1 := ih (m - 1) (by omega) (by omega)
    have h3 := ih (m - 3) (by omega) (by omega)
    have hz : G m = 0 ↔ G (m-3) ≠ 0 ∧ G (m-1) ≠ 0 ∧ 0 ∉ divValues 1 3 m := by
      unfold G
      rw [real_follows (by decide : 0 < 1) (by decide : 1 < 3) 0 m (by omega), mex_eq_zero_iff]
      simp [eq_comm]
    constructor
    · intro he h0
      have ht := hz.mp h0
      omega
    · intro he ht
      apply hz.mpr
      exact ⟨h3.1 (by omega), h1.1 (by omega), by simp [divValues, divisions, he, ht]⟩

private def falseTrace (m : Nat) : Nat :=
  if m < 27 then m - 24
  else mex (falseTrace (m - 3) :: falseTrace (m - 1) :: divValues 1 3 m)
termination_by m

private theorem false_legal : Legal 1 3 24 falseTrace := by
  constructor
  · intro m hm
    rw [falseTrace, ite_eq_right (by omega)]
  · intro m hlo hhi
    rw [falseTrace, ite_eq_left hhi]
    simp only [moves, IMark.moves, ite_eq_left (show 0 < 3 ∧ 3 ≤ m by omega),
      ite_eq_left (show 0 < 1 ∧ 1 ≤ m by omega), List.length_cons]
    omega

private theorem even_options {m : Nat} (hm : 27 ≤ m) (h4 : 4 ∣ m) :
    0 ∉ divValues 1 3 m := by
  intro h
  obtain ⟨q, hq, hz⟩ := List.mem_map.mp h
  obtain ⟨d, hd, _, _, hv, rfl⟩ := mem_divisions.mp hq
  simp at hd
  rcases hd with rfl | rfl
  · exact (real_pattern (m := m/2) (by omega)).1 (by omega) hz
  · exact (real_pattern (m := m/3) (by omega)).1 (by omega) hz

private theorem half_option {m : Nat} (hm : 27 ≤ m) (he : 2 ∣ m) (h4 : ¬ 4 ∣ m)
    (h3 : ¬ 3 ∣ m) : 0 ∈ divValues 1 3 m := by
  apply List.mem_map.mpr
  exact ⟨m / 2, mem_divisions.mpr ⟨2, by decide, by decide, by omega, he, rfl⟩,
    (real_pattern (by omega)).2 (by omega) (by omega)⟩

/-- Four implications encode the needed entries of the periodic pattern. -/
private def Phase (m b : Nat) : Prop :=
  (4 ∣ m → b = 0) ∧ (¬ 2 ∣ m → b ≠ 0) ∧
  (¬ 2 ∣ m → ¬ 3 ∣ m → b = 1) ∧ (2 ∣ m → b ≠ 1) ∧
  (2 ∣ m → ¬ 4 ∣ m → ¬ 3 ∣ m → b ≠ 0)

private theorem phase {m : Nat} (hm : 24 ≤ m) : Phase m (falseTrace m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 27
    · rw [falseTrace, ite_eq_left h]
      unfold Phase
      omega
    have p := ih (m - 1) (by omega) (by omega)
    have q := ih (m - 3) (by omega) (by omega)
    unfold Phase at p q ⊢
    rw [false_legal.1 m (by omega)]
    simp only [mex_eq_zero_iff, Bits.mex_eq_one_iff, ne_eq, List.mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h4
      have he := even_options (by omega) h4
      simp only [he, or_false]
      omega
    · intro ho
      omega
    · intro ho ht
      have he : divValues 1 3 m = [] := by simp [divValues, divisions, ho, ht]
      rw [he]
      simp only [List.not_mem_nil, or_false]
      omega
    · intro he
      omega
    · intro he h4 h3
      have he' := half_option (by omega) he h4 h3
      simp [he']

private theorem real_legal : Legal 1 3 24 G := by
  refine ⟨real_follows (by decide) (by decide) _, ?_⟩
  intro m _ _
  have sub : List.range (G m) ⊆ (moves 1 3 m).map G := by
    intro i hi
    apply mem_of_lt_mex
    have ht := List.mem_range.mp hi
    unfold G at ht ⊢
    rwa [value_eq 1 3 m] at ht
  have := List.nodup_range.length_le_of_subset sub
  simpa using this

/-- At every multiple of four from 24 onwards the legal false trace
is zero while the true game is nonzero. -/
theorem no13 (c : Nat) : ¬ PaperBound 1 3 c := by
  intro h
  let m := 24 + 4*c
  have he := h.tail (by decide) (by decide) false_legal real_legal
    (m := m) (by unfold m; omega)
  have hf := (phase (m := m) (by unfold m; omega)).1 (by unfold m; omega)
  have ht := (real_pattern (m := m) (by unfold m; omega)).1 (by unfold m; omega)
  exact ht (he.symm.trans hf)

end Long
end IMark
