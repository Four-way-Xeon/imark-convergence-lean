import IMark.Research.OddShell14Cells

/-!
# Soundness of the block and parent-child parity tests

Each forbidden assignment has odd population. The true block outcomes
together with their parity bit have even population, as do the four
parity bits of a parent and its three children under the local hypothesis.
-/

namespace IMark.Long.Rank.Phase14.OddShell

open Transfer.Check Density

private def sumBits (x : Env) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBits x f n + (x (f n)).toNat

private theorem agreement {x : Env} {f : Nat → Nat} {mask n : Nat}
    (h : ¬ Holds x (forbid f mask n)) : sumBits x f n = population mask n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forbid,holds_union,not_or] at h
    have b : x (f n) = mask.testBit n := by
      have no := h.2
      cases e : mask.testBit n <;> cases e' : x (f n) <;> simp_all
    rw [sumBits,population,ih h.1,b]

private theorem parity_ok {x : Env} {f : Nat → Nat} {n : Nat}
    (h : sumBits x f n % 2 = 0) (mask : Nat) : Holds x (parity f mask n) := by
  unfold parity
  split
  · apply Classical.byContradiction
    intro no
    rw [agreement no] at h
    omega
  exact holds_top

namespace Witness

variable (x : Witness) {r b i e : Nat}

private theorem sample (hr : r < 16) (hb : b < 25) (hi : i < 5) :
    (x.env (p r (3+5*b+i))).toNat = mark 1 4 (5*x.index r b-1+i) := by
  have := x.height hr
  have he : x.heap r (3+5*b+i) = 5*x.index r b-1+i := by unfold heap index; omega
  rw [x.val_p hr (by omega), trueBit, he]
  unfold mark
  split <;> simp_all

private theorem flag (hr : r < 16) (hb : b < 25) :
    (x.env (odd r b)).toNat = hits (x.index r b) % 2 := by
  rw [x.val_odd hr (by omega)]
  by_cases h : hits (x.index r b) % 2 = 1
  · simp [h]
  simp [show hits (x.index r b) % 2 = 0 by omega]

private theorem block_ok (hr : r < 16) (hb : b < 25) (j : Nat) :
    Holds x.env (parity (block r b) j 6) := by
  apply parity_ok
  simp only [sumBits,block,Nat.reduceLT,↓reduceIte,x.flag hr hb]
  rw [x.sample hr hb (i := 0) (by decide),x.sample hr hb (i := 1) (by decide),
    x.sample hr hb (i := 2) (by decide),x.sample hr hb (i := 3) (by decide),
    x.sample hr hb (i := 4) (by decide)]
  simp only [hits,window,count,total,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,Nat.zero_add]
  omega

private theorem family_ok (hr : r < 16) (hs : r%4 ≠ 3) (he : e < 3)
    (hl : 24+e ≤ 3*b) (hu : 3*b ≤ 46+e) (ha : x.center (r+1)%3 = e) (j : Nat) :
    Holds x.env (parity (family r b (3*b-24-e)) j 4) := by
  let a := 3*b-24-e
  have ht : r+1 < 16 := by omega
  have hc : x.center r = x.center (r+1)/3 := x.center_three ht (by omega)
  have hp := x.height hr
  have child (t : Nat) : x.index (r+1) (a+t) = 3*x.index r b+t := by
    unfold index a
    omega
  have tab : ∀ r : Fin 16, r.val%4 ≠ 3 → 3 ≤ denom r.val ∧ denom r.val ≤ 216 := by
    decide +kernel
  have hd : 3 ≤ denom r ∧ denom r ≤ 216 := tab ⟨r,hr⟩ hs
  have hi : x.n/216 ≤ x.center r := Nat.div_le_div_left hd.2 (by omega)
  have lo : x.center r ≤ x.n/3 := Nat.div_le_div_left hd.1 (by decide)
  have law := x.law (x.index r b) (by unfold index; omega) (by unfold index; omega)
  unfold evenAt at law
  apply parity_ok
  change ((0 + (x.env (odd r b)).toNat) + (x.env (odd (r+1) (a+0))).toNat +
    (x.env (odd (r+1) (a+1))).toNat + (x.env (odd (r+1) (a+2))).toNat) % 2 = 0
  rw [x.flag hr (by omega),x.flag ht (b := a+0) (by unfold a; omega),
    x.flag ht (b := a+1) (by unfold a; omega),x.flag ht (b := a+2) (by unfold a; omega),
    child,child,child,Nat.add_zero (3*x.index r b)]
  omega

private theorem test_ok (hr : r < 16) (b : Nat) (he : e < 3) (j : Nat) :
    Holds x.env (test r b e j) := by
  unfold test
  split
  · rename_i h
    rw [holds_union,holds_neg,x.val_clk (by omega) (Or.inr rfl) he,decide_eq_false_iff_not]
    by_cases hc : x.center (r+1)%3 = e
    · exact Or.inr (x.family_ok hr h.1 he h.2.1 h.2.2 hc _)
    · exact Or.inl hc
  · exact holds_top

private theorem part_ok (k i j : Nat) : Holds x.env (part k i j) := by
  unfold part
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok _ _
  split
  · have h₀ : x.center 15 = x.n := by rw [center,show denom 15 = 1 by decide,Nat.div_one]
    split
    · rw [holds_pos,x.val_p (by decide) (by decide),trueBit,decide_eq_true_eq,heap,h₀,
        Nat.add_sub_cancel]
      exact x.current
    rw [holds_neg,x.val_p (by decide) (by decide),trueBit,decide_eq_false_iff_not,heap,h₀,
      show 5*x.n+59-64 = 5*x.n-5 by omega]
    exact x.previous
  split
  · split
    · exact x.block_ok (by omega) (by omega) _
    · exact holds_top
  split
  · exact x.test_ok (by omega) _ (by omega) _
  · exact holds_top

theorem input_ok (u : Nat) : Holds x.env (input u) := x.part_ok _ _ _

end Witness
end IMark.Long.Rank.Phase14.OddShell
