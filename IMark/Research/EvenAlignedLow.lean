import IMark.Research.Tracks

/-!
# The two lower layers for steps 4 and v congruent to 4 modulo 16

The odd heaps have scores 0, 1, 1, 0 in the classes 1, 3, 5, 7
modulo eight. Heaps twice an odd number have scores 2, 0, 2, 1
in the classes 2, 6, 10, 14 modulo sixteen, except that heap 2
has score 1. The exceptional score is still nonzero, as required
by the induction for the class 6.
-/

namespace IMark.Long.EvenAligned

variable {v n r : Nat}

private theorem score (pos : 0 < n) (lt : 4 < v)
    (test : ∀ i, i ≤ r →
      (((4 ≤ n ∧ value 4 v (n-4) = i) ∨ (v ≤ n ∧ value 4 v (n-v) = i) ∨
       (2 ∣ n ∧ value 4 v (n/2) = i) ∨ (3 ∣ n ∧ value 4 v (n/3) = i)) ↔ i < r)) :
    value 4 v n = r := by
  let xs := (moves 4 v n).map (value 4 v)
  have mem (i : Nat) (hi : i ≤ r) : i ∈ xs ↔ i < r := by
    rw [← test i hi]
    have eq : i ∈ (divisions [2,3] n).map (value 4 v) ↔
        (2 ∣ n ∧ value 4 v (n/2) = i) ∨ (3 ∣ n ∧ value 4 v (n/3) = i) := by
      by_cases two : 2 ∣ n <;> by_cases three : 3 ∣ n <;>
        simp [divisions,pos,two,three,eq_comm]
    unfold xs moves IMark.moves
    split <;> split <;> simp only [List.map_cons,List.mem_cons,eq] <;> grind
  rw [value_eq]
  change mex xs = r
  by_cases small : mex xs < r
  · exact False.elim (mex_not_mem xs ((mem _ (Nat.le_of_lt small)).mpr small))
  by_cases large : r < mex xs
  · have := (mem r (Nat.le_refl _)).mp (mem_of_lt_mex large)
    omega
  omega

theorem four_odd (lt : 4 < v) (row : v%8 = 4) (odd : n%2 = 1) :
    (n%8 = 1 ∨ n%8 = 7 → value 4 v n = 0) ∧
    (n%8 = 3 ∨ n%8 = 5 → value 4 v n = 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro e
      have a (h : 4 ≤ n) := (ih (n-4) (by omega) (by omega)).2 (by omega)
      have b (h : v ≤ n) := (ih (n-v) (by omega) (by omega)).2 (by omega)
      have c (h : 3 ∣ n) := (ih (n/3) (by omega) (by omega)).2 (by omega)
      apply score (by omega) lt
      intro i hi
      omega
    intro e
    have a (h : 4 ≤ n) := (ih (n-4) (by omega) (by omega)).1 (by omega)
    have b (h : v ≤ n) := (ih (n-v) (by omega) (by omega)).1 (by omega)
    have c (h : 3 ∣ n) := (ih (n/3) (by omega) (by omega)).1 (by omega)
    apply score (by omega) lt
    intro i hi
    omega

theorem four_twice (lt : 4 < v) (row : v%16 = 4) (two : n%4 = 2) :
    (n%16 = 6 → value 4 v n = 0) ∧
    (n = 2 ∨ n%16 = 14 → value 4 v n = 1) ∧
    (n ≠ 2 → n%16 = 2 ∨ n%16 = 10 → value 4 v n = 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨fun e => ?_,fun e => ?_,fun ne e => ?_⟩
    · have win (m : Nat) (small : m < n) (phase : m%16 = 2) : value 4 v m ≠ 0 := by
        have all := ih m small (by omega)
        by_cases tiny : m = 2
        · rw [all.2.1 (.inl tiny)];decide
        rw [all.2.2 tiny (.inl phase)];decide
      have a := win (n-4) (by omega) (by omega)
      have b (h : v ≤ n) := win (n-v) (by omega) (by omega)
      have c (h : 3 ∣ n) := win (n/3) (by omega) (by omega)
      have q := (four_odd lt (by omega) (by omega : n/2%2 = 1)).2 (by omega)
      apply score (by omega) lt
      intro i hi
      omega
    · have a (h : 4 ≤ n) := (ih (n-4) (by omega) (by omega)).2.2 (by omega) (by omega)
      have b (h : v ≤ n) := (ih (n-v) (by omega) (by omega)).2.2 (by omega) (by omega)
      have c (h : 3 ∣ n) := (ih (n/3) (by omega) (by omega)).2.2 (by omega) (by omega)
      have q := (four_odd lt (by omega) (by omega : n/2%2 = 1)).1 (by omega)
      apply score (by omega) lt
      intro i hi
      omega
    rcases e with e|e
    · have a := (ih (n-4) (by omega) (by omega)).2.1 (by omega)
      have b (h : v ≤ n) := (ih (n-v) (by omega) (by omega)).2.1 (by omega)
      have c (h : 3 ∣ n) := (ih (n/3) (by omega) (by omega)).1 (by omega)
      have q := (four_odd lt (by omega) (by omega : n/2%2 = 1)).1 (by omega)
      apply score (by omega) lt
      intro i hi
      omega
    have a := (ih (n-4) (by omega) (by omega)).1 (by omega)
    have b (h : v ≤ n) := (ih (n-v) (by omega) (by omega)).1 (by omega)
    have c (h : 3 ∣ n) := (ih (n/3) (by omega) (by omega)).2.1 (by omega)
    have q := (four_odd lt (by omega) (by omega : n/2%2 = 1)).2 (by omega)
    apply score (by omega) lt
    intro i hi
    omega

end IMark.Long.EvenAligned
