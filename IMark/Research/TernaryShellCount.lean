import IMark.Research.TernaryShell
import IMark.Research.GrowthDisk

/-!
# Counting distinct points in a shell

Use the first 3^r cells of the interval at resolution r. Their union
has multiplicative width at most two. For each of the U+1 dyadic
exponents, a marked heap can visit at most one of these cells, even
when different cells use different ternary exponents.
-/

namespace IMark.Long.PebbleScale

variable {P : Nat → Prop} {A d U M i j z : Nat}

private def Cell (d A i z : Nat) : Prop :=
  ∃ k, d*(A+i)*3^k < z ∧ z < d*(A+i+1)*3^k

private theorem separate (ij : i < j) (hj : j < A)
    (h : Cell d A i z) (g : Cell d A j z) : False := by
  obtain ⟨p,lo,hi⟩ := h
  obtain ⟨q,lo',hi'⟩ := g
  by_cases e : p ≤ q
  · have le := Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega : A+i+1 ≤ A+j))
      (Nat.pow_le_pow_right (by decide : 0 < 3) e)
    exact (Nat.not_le_of_lt lo') (Nat.le_trans (Nat.le_of_lt hi) le)
  · have le := Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega : A+j+1 ≤ (A+i)*3))
      (Nat.le_refl (3^q))
    rw [← Nat.mul_assoc d, Nat.mul_assoc _ 3, Nat.mul_comm 3 (3^q), ← Nat.pow_succ] at le
    have up := Nat.mul_le_mul_left (d*(A+i))
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : q+1 ≤ p))
    exact (Nat.not_le_of_lt lo) (Nat.le_trans (Nat.le_of_lt hi') (Nat.le_trans le up))

private def names (L : List Nat) (U : Nat) : List Nat :=
  L.flatMap fun y => (List.range (U+1)).map fun u => 2^u*y

private theorem size (L : List Nat) (U : Nat) : (names L U).length = L.length*(U+1) := by
  induction L with
  | nil => simp [names]
  | cons y L ih =>
    unfold names at *
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The threshold may depend on r. The shell width does not. -/
theorem ShellDenseAt.count (h : ShellDenseAt P d U M) (r : Nat) :
    ∃ R : Nat, ∀ Y : Nat, R ≤ Y → ∀ L : List Nat,
      (∀ y, Y ≤ y → y < M*Y → P y → y ∈ L) → 3^r ≤ L.length*(U+1) := by
  obtain ⟨a,b,ha,hb,hit⟩ := h
  obtain ⟨R,all⟩ := hit r 0
  refine ⟨R,?_⟩
  intro Y hY L cover
  let A := a*3^r
  have high : 3^r ≤ A := Nat.le_mul_of_pos_left _ ha
  have space : A+3^r ≤ b*3^r := by
    have h := Nat.mul_le_mul_right (3^r) hb
    rwa [Nat.succ_mul] at h
  have select (i : Nat) : ∃ z : Nat, i < 3^r → z ∈ names L U ∧ Cell d A i z := by
    by_cases e : i < 3^r
    · obtain ⟨y,u,j,lo,hi,py,hu,_,left,right⟩ :=
        all Y hY (A+i) (Nat.le_add_right _ _) (by omega)
      exact ⟨2^u*y,fun _ => ⟨List.mem_flatMap.mpr
        ⟨y,cover y lo hi py,List.mem_map.mpr ⟨u,List.mem_range.mpr (by omega),rfl⟩⟩,
        j,left,right⟩⟩
    exact ⟨0,fun he => (e he).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp select
  let picks := (List.range (3^r)).map f
  have distinct : picks.Nodup := by
    unfold picks
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    intro eq
    have w := (hf i hi).2
    rw [eq] at w
    exact separate ij (by omega) w (hf j hj).2
  have sub : picks ⊆ names L U := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact (hf i (List.mem_range.mp hi)).1
  simpa only [picks,List.length_map,List.length_range,size] using
    distinct.length_le_of_subset sub

/-- No unbounded sequence of shells of this width can have bounded
counts. In particular the condition Often is impossible. -/
theorem ShellDenseAt.not_often (h : ShellDenseAt P d U M) : ¬ IMark.GrowthDisk.Often P := by
  intro sparse
  obtain ⟨K,thin⟩ := sparse M
  obtain ⟨R,large⟩ := h.count (K*(U+1))
  obtain ⟨Y,hy,L,hk,mem⟩ := thin R
  have le := large Y hy L (fun y lo hi p => (mem y).mpr ⟨lo,hi,p⟩)
  exact Nat.not_le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))
    (Nat.le_trans le (Nat.mul_le_mul_right _ hk))

theorem ShellDense.not_often (h : ShellDense P d U) : ¬ IMark.GrowthDisk.Often P := by
  obtain ⟨M,hm⟩ := h
  exact hm.not_often

end IMark.Long.PebbleScale
