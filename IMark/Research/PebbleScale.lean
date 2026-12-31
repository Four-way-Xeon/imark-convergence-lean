import IMark.Research.PebbleScaleDefs

/-!
# A bounded forward displacement gives a ternary cover

Send all marked heaps between the lower and upper cutoffs to one
common high shell. For each marked point y in that shell, retain the
coordinates y, 2y, ..., 2^U y. The total number of coordinates is
bounded independently of the cutoff.
-/

namespace IMark.Long.PebbleScale

private def coordinates (L : List Nat) (U : Nat) : List Nat :=
  L.flatMap fun y => (List.range (U+1)).map fun u => 2^u*y

private theorem length (L : List Nat) (U : Nat) :
    (coordinates L U).length = L.length * (U+1) := by
  induction L with
  | nil => simp [coordinates]
  | cons y L ih =>
    unfold coordinates at *
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem member {L : List Nat} {U K y u : Nat}
    (hi : L.length ≤ K) (hy : y ∈ L) (hu : u ≤ U) :
    ∃ i, i < K*(U+1) ∧ (coordinates L U).getD i 0 = 2^u*y := by
  have he : 2^u*y ∈ coordinates L U := List.mem_flatMap.mpr
    ⟨y,hy,List.mem_map.mpr ⟨u,List.mem_range.mpr (by omega),rfl⟩⟩
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp he
  refine ⟨i,Nat.lt_of_lt_of_le h ?_,?_⟩
  · rw [length]
    exact Nat.mul_le_mul_right _ hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact e

/-- The counts need only be bounded on arbitrarily distant shells.
Choose one of them beyond the entire prefix to be covered. -/
theorem forwardCover_of_often {P : Nat → Prop} {U : Nat}
    (climb : ∃ B E M : Nat, ∀ x n : Nat, B ≤ x → x ≤ n → P x →
      ∃ y u v : Nat, n ≤ y ∧ y < M*n ∧ P y ∧ u ≤ U ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E)
    (sparse : ∀ M : Nat, ∃ K : Nat, ∀ R : Nat, ∃ n : Nat, R ≤ n ∧
      ∃ L : List Nat, L.length ≤ K ∧ ∀ x, x ∈ L ↔ n ≤ x ∧ x < M*n ∧ P x) :
    ForwardCover P := by
  obtain ⟨B,E,M,up⟩ := climb
  obtain ⟨K,thin⟩ := sparse M
  refine ⟨K*(U+1),E,B,?_⟩
  intro Y _
  obtain ⟨n,hn,L,hi,hs⟩ := thin Y
  refine ⟨fun i => (coordinates L U).getD i 0,?_⟩
  intro x hB htop p
  obtain ⟨y,u,v,lo,hi',py,hu,ha,hb⟩ := up x n hB (by omega) p
  obtain ⟨i,lt,e⟩ := member hi ((hs y).mpr ⟨lo,hi',py⟩) hu
  refine ⟨i,v,lt,?_,?_⟩
  · dsimp only
    rwa [e, Nat.mul_comm E]
  · dsimp only
    rw [e, Nat.mul_comm E, ← Nat.mul_add]
    exact ha

/-- The version with bounds at every positive starting heap. -/
theorem forwardCover {P : Nat → Prop} {U : Nat}
    (climb : ∃ B E M : Nat, ∀ x n : Nat, B ≤ x → x ≤ n → P x →
      ∃ y u v : Nat, n ≤ y ∧ y < M*n ∧ P y ∧ u ≤ U ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E)
    (sparse : ∀ M : Nat, ∃ K : Nat, ∀ n : Nat, 0 < n →
      ∃ L : List Nat, L.length ≤ K ∧ ∀ x, x ∈ L ↔ n ≤ x ∧ x < M*n ∧ P x) :
    ForwardCover P := by
  apply forwardCover_of_often climb
  intro M
  obtain ⟨K,thin⟩ := sparse M
  exact ⟨K,fun R => ⟨R+1,by omega,thin _ (by omega)⟩⟩

end IMark.Long.PebbleScale
