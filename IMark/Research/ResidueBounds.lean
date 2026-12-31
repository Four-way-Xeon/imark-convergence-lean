import IMark.Research.ResidueHitData

/-!
# Positive lower densities for four individual residue classes

`count u v r N` counts the heaps below `N` with game value zero and
residue `r` modulo five. Each inequality holds for every `N`. Thus,
for example, the first class has lower density at least 1/64800 in
the natural numbers. The window bounds also work at every start.

There is no hypothesis of synchronization or eventual periodicity.
-/

namespace IMark.Long.ResidueHits

theorem count14_one (N : Nat) : N ≤ 64800 * count 1 4 1 N + 5461 :=
  count_bound hit11 (by decide) N

theorem count14_four (N : Nat) : N ≤ 103680 * count 1 4 4 N + 7864 :=
  count_bound hit14 (by decide) N

theorem count23_two (N : Nat) : N ≤ 259200 * count 2 3 2 N + 16622 :=
  count_bound hit22 (by decide) N

theorem count23_three (N : Nat) : N ≤ 35640 * count 2 3 3 N + 4103 :=
  count_bound hit23 (by decide) N

theorem window14_one (N : Nat) :
    ∃ m, N ≤ m ∧ m ≤ 144*N + 9781 ∧ m%5 = 1 ∧ value 1 4 m = 0 :=
  window hit11 (by decide) 144 (by decide) N

theorem window14_four (N : Nat) :
    ∃ m, N ≤ m ∧ m ≤ 216*N + 14344 ∧ m%5 = 4 ∧ value 1 4 m = 0 :=
  window hit14 (by decide) 216 (by decide) N

theorem window23_two (N : Nat) :
    ∃ m, N ≤ m ∧ m ≤ 432*N + 29582 ∧ m%5 = 2 ∧ value 2 3 m = 0 :=
  window hit22 (by decide) 432 (by decide) N

theorem window23_three (N : Nat) :
    ∃ m, N ≤ m ∧ m ≤ 108*N + 7343 ∧ m%5 = 3 ∧ value 2 3 m = 0 :=
  window hit23 (by decide) 108 (by decide) N

end IMark.Long.ResidueHits
