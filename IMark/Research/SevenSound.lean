import IMark.Research.SevenPairs

namespace IMark.Long.Seven.Pairs

variable {u v a b m d r special : Nat} {f g : Nat → Nat} {data : Array Nat}

private theorem legal_le (hf : Legal u v a f) (hm : a ≤ m) : f m ≤ 4 := by
  have hdiv : (divisions [2,3] m).length ≤ 2 := List.length_filterMap_le _ _
  by_cases h : m < a+v
  · have ht := hf.2 m hm h
    unfold moves IMark.moves at ht
    split at ht <;> split at ht <;> simp only [List.length_cons] at ht <;> omega
  let xs := f (m-v) :: f (m-u) :: divValues u v m
  have he : f m = mex xs := hf.1 m (by omega)
  have sub : List.range (f m) ⊆ xs := by
    intro x hx
    have := List.mem_range.mp hx
    exact mem_of_lt_mex (by omega)
  have := List.nodup_range.length_le_of_subset sub
  simp only [List.length_range, xs, divValues, List.length_cons, List.length_map] at this
  omega

/-- A successful finite check covers the actual pair at every offset,
including any legal initial values at the shifted starting point. -/
private theorem inside (hu : 0 < u) (hv : u < 7-u)
    (hc : valid u r d special data = true) (ha : a ≤ b) (hr : b%42 = r)
    (ho : ∀ m, b+(7-u) ≤ m → divValues u (7-u) m ∈ options u (m%42))
    (hs : special = 0 ∨ 1 ∈ divValues u (7-u) (b+special))
    (hf : Legal u (7-u) a f) (hg : Legal u (7-u) a g) :
    ∀ i, i < d+(7-u) → (f (b+i), g (b+i)) ∈ row data i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have he := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))).1
    by_cases h : i < 7-u
    · rw [ite_eq_left h] at he
      have hl : a ≤ b+i := by omega
      have hf' := legal_le hf hl
      have hg' := legal_le hg hl
      simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem] at he
      exact he _ (by omega) _ (by omega)
    rw [ite_eq_right h] at he
    have hd := ho (b+i) (by omega)
    rw [show (b+i)%42 = (r+i)%42 by omega] at hd
    have ht := Bool.or_eq_true_iff.mp (List.all_eq_true.mp he _ hd)
    rcases ht with he' | hs'
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he'
      have hi' := he'.1
      subst special
      rcases hs with hs | hs
      · omega
      have := List.contains_iff_mem.mpr hs
      simp_all
    simp only [List.all_eq_true, List.contains_iff_mem] at hs'
    rw [hf.1 (b+i) (by omega), hg.1 (b+i) (by omega),
      show b+i-(7-u) = b+(i-(7-u)) by omega, show b+i-u = b+(i-u) by omega]
    exact hs' _ (ih (i-(7-u)) (by omega) (by omega)) _ (ih (i-u) (by omega) (by omega))

theorem tail (hu : 0 < u) (hv : u < 7-u) (hc : valid u r d special data = true)
    (ha : a ≤ b) (hr : b%42 = r)
    (ho : ∀ m, b+(7-u) ≤ m → divValues u (7-u) m ∈ options u (m%42))
    (hs : special = 0 ∨ 1 ∈ divValues u (7-u) (b+special))
    (hf : Legal u (7-u) a f) (hg : Legal u (7-u) a g) (hm : b+d ≤ m) :
    f m = g m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < b+d+(7-u)
    · have hi : m-b < d+(7-u) := by omega
      have ht := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr hi))).2
      have hz := inside hu hv hc ha hr ho hs hf hg _ hi
      rw [Nat.add_sub_of_le (by omega : b ≤ m)] at hz
      simp only [Bool.or_eq_true_iff, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at ht
      exact (ht.resolve_left (by omega)) _ hz
    rw [hf.1 m (by omega), hg.1 m (by omega), ih (m-u) (by omega) (by omega),
      ih (m-(7-u)) (by omega) (by omega)]

end IMark.Long.Seven.Pairs
