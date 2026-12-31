import IMark.Research.SparseFactsSearch
import IMark.Research.Tracks

/-!
# Exact local waiting times for the complete numerical game

Unlike a zero-indicator test, a full-value test compares every value
in the guessed game. It may take longer to converge. The final two
numerical outputs below are distinguished by the last seed alone.
-/

namespace IMark.Long.Sparse

variable {u v a n m c r s x : Nat} {f g : Nat → Nat}

def FullBound (u v a c : Nat) : Prop :=
  ∀ f g, Legal u v a f → Legal u v a g →
    ∀ i, a+c ≤ i → f i = g i

/-- The two outcomes at the last possible numerical discrepancy. -/
structure Numerical (u v a n r s : Nat) : Prop where
  valid : 0 < u ∧ u < v ∧ v ≤ a ∧ 0 < n ∧ r ≠ s
  last : ∀ f, Follows u v a f →
    f (a+(n-1)) = if f (a+(v-1)) = 0 then r else s
  tail : ∀ f g, Follows u v a f → Follows u v a g →
    ∀ i, a+n ≤ i → f i = g i

theorem Numerical.exact (h : Numerical u v a n r s) (c : Nat) :
    FullBound u v a c ↔ n ≤ c := by
  obtain ⟨hu,hv,ha,hn,ne⟩ := h.valid
  constructor
  · intro hc
    by_cases he : n ≤ c
    · exact he
    have hz := guess_legal hu hv ha (by decide : 0 ≤ 1)
    have ho := guess_legal hu hv ha (Nat.le_refl 1)
    have bad := hc _ _ hz ho (a+(n-1)) (by omega)
    have seed (b : Nat) : guess u v a b (a+(v-1)) = b := by
      rw [guess,ite_eq_right (by omega)]
    rw [h.last _ hz.1,h.last _ ho.1,seed,seed,ite_eq_left rfl,
      ite_eq_right Nat.one_ne_zero] at bad
    exact False.elim (ne bad)
  · exact fun he _ _ hf hg _ hi => h.tail _ _ hf.1 hg.1 _ (by omega)

theorem Numerical.lower (h : Numerical u v a n r s) (c : Nat) (hc : PaperBound u v c) :
    n ≤ c :=
  (h.exact c).mp fun _ _ hf hg _ hi => hc.tail h.valid.1 h.valid.2.1 hf hg hi

/-- Any complete update window of equal values gives the full tail. -/
theorem complete (hu : 0 < u) (hv : u < v)
    (hf : Follows u v a f) (hg : Follows u v a g)
    (hw : ∀ i, i < v → f (a+n+i) = g (a+n+i)) :
    ∀ i, a+n ≤ i → f i = g i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hs : i < a+n+v
    · simpa only [Nat.add_sub_of_le hi] using hw (i-(a+n)) (by omega)
    rw [hf _ (by omega),hg _ (by omega),ih (i-v) (by omega) (by omega),
      ih (i-u) (by omega) (by omega)]

namespace Facts

/-- The one layer as a Boolean update with a known zero test. -/
theorem first (hf : Follows u v a f) (hm : a+v ≤ m) :
    f m = 1 ↔ f m ≠ 0 ∧ f (m-v) ≠ 1 ∧ f (m-u) ≠ 1 ∧ 1 ∉ divValues u v m := by
  have eq (xs : List Nat) : mex xs = 1 ↔ mex xs ≠ 0 ∧ 1 ∉ xs := by
    constructor
    · intro h
      exact ⟨by omega,by rw [← h]; exact mex_not_mem _⟩
    · rintro ⟨h,h₁⟩
      by_cases hl : 1 < mex xs
      · exact False.elim (h₁ (mem_of_lt_mex hl))
      omega
  rw [hf _ hm,eq]
  simp [eq_comm]

theorem no_div (hm : m%6 = 1 ∨ m%6 = 5) : divValues u v m = [] := by
  simp [divValues,divisions,show ¬2 ∣ m by omega,show ¬3 ∣ m by omega]

theorem singleton (hx : x ∈ divValues u v m)
    (hm : m%6 = 2 ∨ m%6 = 3 ∨ m%6 = 4) : divValues u v m = [x] := by
  by_cases h : 2 ∣ m
  · simp [divValues,divisions,h,show ¬3 ∣ m by omega,show 0 < m by omega] at hx ⊢
    exact hx.symm
  · simp [divValues,divisions,h,show 3 ∣ m by omega,show 0 < m by omega] at hx ⊢
    exact hx.symm

theorem gate_bit {b k w i : Nat} {z : Bool} (hr : Reads u v b k w) (hi : i < k)
    (hz : w.testBit i = z) (he : m = b+i) : Gate u v m 0 z := by
  rw [he]
  have hv := (hr _ hi).trans hz
  cases z
  · change 0 ∉ divValues u v (b+i)
    exact of_decide_eq_false hv
  · change 0 ∈ divValues u v (b+i)
    exact of_decide_eq_true hv

theorem not_first (hf : Follows u v a f) (hm : a+v ≤ m)
    (hh : f (m-v) = 1 ∨ f (m-u) = 1 ∨ 1 ∈ divValues u v m) : f m ≠ 1 := by
  intro h
  obtain ⟨_,hl,hr,hd⟩ := (first hf hm).mp h
  exact hh.elim hl (fun alt => alt.elim hr hd)

end Facts
end IMark.Long.Sparse
