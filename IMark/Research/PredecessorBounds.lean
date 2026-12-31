import IMark.Research.PredecessorData
import IMark.Research.Grid

/-!
# Finite windows deciding whether the zero residue ever returns

For either starred game the statements below hold at every cutoff
`N`. They do not assert that an empty window occurs. Such a window
would be a finite witness of nonconvergence.
-/

namespace IMark.Long.Predecessor

variable {g : Spec} {x u v N : Nat}

/-- The selected predecessor remains a multiple of five. -/
theorem Earlier.five (h : Earlier g x) (hd : 5 ∣ x) :
    ∃ m, 0 < m ∧ m < x ∧ 5 ∣ m ∧ value g.u g.v m = 0 ∧ x ≤ g.scale*m + g.lag := by
  obtain ⟨i, j, t, m, hp, hm, hs, hl, he, hz⟩ := h
  have hc : Nat.Coprime 5 (2^i * 3^j) :=
    (Nat.Coprime.pow_right i (by decide : Nat.Coprime 5 2)).mul_right
      (Nat.Coprime.pow_right j (by decide : Nat.Coprime 5 3))
  refine ⟨m, hp, hm, ?_, hz, ?_⟩
  · apply hc.dvd_of_dvd_mul_left
    rw [he] at hd
    exact (Nat.dvd_add_left (Nat.dvd_mul_right 5 t)).mp hd
  · rw [he]
    exact Nat.add_le_add (Nat.mul_le_mul_right m hs) hl

theorem five14 (hx : 670 ≤ x) (hd : 5 ∣ x) (hz : value 1 4 x = 0) :
    ∃ m, 0 < m ∧ m < x ∧ 5 ∣ m ∧ value 1 4 m = 0 ∧ x ≤ 108*m + 525 :=
  (earlier14 hx hz).five hd

theorem five23 (hx : 954 ≤ x) (hd : 5 ∣ x) (hz : value 2 3 x = 0) :
    ∃ m, 0 < m ∧ m < x ∧ 5 ∣ m ∧ value 2 3 m = 0 ∧ x ≤ 24*m + 665 :=
  (earlier23 hx hz).five hd

/-- Inclusive upper endpoint of the finite test interval. -/
def limit (g : Spec) (N : Nat) := max (g.start-1) (g.scale*(N-1) + g.lag)

theorem window (h : ∀ {z}, g.start ≤ z → value g.u g.v z = 0 → Earlier g z) :
    (∃ x, N ≤ x ∧ 5 ∣ x ∧ value g.u g.v x = 0) ↔
      ∃ m, N ≤ m ∧ m ≤ limit g N ∧ 5 ∣ m ∧ value g.u g.v m = 0 := by
  constructor
  · rintro ⟨x, hn, hd, hz⟩
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases he : x ≤ limit g N
      · exact ⟨x, hn, he, hd, hz⟩
      unfold limit at he
      obtain ⟨m, _, hm, hd', hz', hs⟩ := (h (by omega) hz).five hd
      have hl : N ≤ m := by
        by_cases hb : N ≤ m
        · exact hb
        have := Nat.mul_le_mul_left g.scale (show m ≤ N-1 by omega)
        omega
      exact ih m hm hl hd' hz'
  · rintro ⟨m, hn, _, hd, hz⟩
    exact ⟨m, hn, hd, hz⟩

theorem window14 (N : Nat) :
    (∃ x, N ≤ x ∧ 5 ∣ x ∧ value 1 4 x = 0) ↔
      ∃ m, N ≤ m ∧ m ≤ max 669 (108*(N-1)+525) ∧ 5 ∣ m ∧ value 1 4 m = 0 :=
  window (g := spec14) (N := N) earlier14

theorem window23 (N : Nat) :
    (∃ x, N ≤ x ∧ 5 ∣ x ∧ value 2 3 x = 0) ↔
      ∃ m, N ≤ m ∧ m ≤ max 953 (24*(N-1)+665) ∧ 5 ∣ m ∧ value 2 3 m = 0 :=
  window (g := spec23) (N := N) earlier23

private theorem deep_of_empty (h : ¬∃ x, N ≤ x ∧ 5 ∣ x ∧ value u v x = 0) :
    Grid.Deep u v := by
  intro k
  let a := 5*(N+1)
  have hp : 0 < 6^k := Nat.pow_pos (by decide)
  refine ⟨6^k*a, Nat.mul_pos hp (by unfold a; omega), Nat.dvd_mul_right _ _, ?_⟩
  intro i j hij hz
  have hd : 2^i * 3^j ∣ 6^k := by
    rw [show 6^k = 2^k * 3^k from Nat.mul_pow 2 3 k]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
  obtain ⟨q, hq⟩ := hd
  have hq' : 0 < q := by
    by_cases he : q = 0
    · rw [he, Nat.mul_zero] at hq
      omega
    · omega
  have hpos : 0 < 2^i * 3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [Nat.div_div_eq_div_mul, hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos] at hz
  refine h ⟨q*a, ?_, Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 5 (N+1)) _, hz⟩
  have := Nat.mul_le_mul_right a (show 1 ≤ q by omega)
  rw [Nat.one_mul] at this
  exact Nat.le_trans (by unfold a; omega) this

theorem no_bound14
    (h : ∀ m, N ≤ m → m ≤ max 669 (108*(N-1)+525) → 5 ∣ m → value 1 4 m ≠ 0) :
    ¬ ∃ c, PaperBound 1 4 c := by
  apply Grid.no_bound14
  apply deep_of_empty (N := N)
  intro ht
  obtain ⟨m, hl, hr, hd, hz⟩ := (window14 N).mp ht
  exact h m hl hr hd hz

theorem no_bound23
    (h : ∀ m, N ≤ m → m ≤ max 953 (24*(N-1)+665) → 5 ∣ m → value 2 3 m ≠ 0) :
    ¬ ∃ c, PaperBound 2 3 c := by
  apply Grid.no_bound23
  apply deep_of_empty (N := N)
  intro ht
  obtain ⟨m, hl, hr, hd, hz⟩ := (window23 N).mp ht
  exact h m hl hr hd hz

end IMark.Long.Predecessor
