import IMark.Research.Transfer14BalanceCount
import IMark.Research.Transfer14BalanceCells

/-!
# Real game counts satisfy the input constraints

The two flags of a block sum to its shortage. In the parent-child
constraint the parent flags are complemented. The sum of all eight
digits is therefore at most two under the local count inequality.
-/

namespace IMark.Long.Rank.Phase14.Balance.Witness

open Transfer.Check Density

variable (x : Witness) {r b e i : Nat}

private theorem flags (hr : r < 9) (hb : b < 13) :
    (x.env (loss r b)).toNat + (x.env (empty r b)).toNat = shortage (x.index r b) := by
  rw [x.val_loss hr (by omega), x.val_empty hr (by omega)]
  have bound : shortage (x.index r b) ≤ 2 := by unfold shortage; omega
  rcases (show shortage (x.index r b) = 0 ∨ shortage (x.index r b) = 1 ∨
      shortage (x.index r b) = 2 by omega) with h|h|h <;> rw [h] <;> decide

private theorem sample (hr : r < 9) (hb : b < 13) (hi : i < 5) :
    (x.env (p r (3+5*b+i))).toNat = mark 1 4 (5*x.index r b-1+i) := by
  have := x.height hr
  have he : x.heap r (3+5*b+i) = 5*x.index r b-1+i := by unfold heap index; omega
  rw [x.val_p hr (by omega), trueBit, he]
  unfold mark
  split <;> simp_all

private theorem block_sum (hr : r < 9) (hb : b < 13) :
    total (digit x.env (blockAtoms r b) 0) 0 8 = 2 := by
  simp only [total,digit,blockAtoms,Nat.reduceAdd,Nat.reduceLT,Nat.reduceSub,ite_true,ite_false]
  change (x.env (loss r b)).toNat + ((x.env (empty r b)).toNat +
    ((x.env (p r (3+5*b+0))).toNat + ((x.env (p r (3+5*b+1))).toNat +
    ((x.env (p r (3+5*b+2))).toNat + ((x.env (p r (3+5*b+3))).toNat +
    ((x.env (p r (3+5*b+4))).toNat + ((x.env blank).toNat + 0))))))) = 2
  rw [x.sample hr hb (by decide), x.sample hr hb (by decide), x.sample hr hb (by decide),
    x.sample hr hb (by decide), x.sample hr hb (by decide), x.val_blank]
  have hf := x.flags hr hb
  have hw := (window_info (u := 1) (v := 4) (.inl ⟨rfl,rfl⟩) (5*x.index r b-1)).1
  unfold shortage at hf
  unfold window count at hf hw
  simp only [total,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at hf hw
  simp only [Bool.toNat_false,Nat.add_zero]
  omega

private theorem complement (a : Bool) : (!a).toNat + a.toNat = 1 := by cases a <;> decide

private theorem triple_sum (hr : r < 9) (hs : r%3 ≠ 2) (he : e < 3)
    (hl : 12+e ≤ 3*b) (hu : 3*b ≤ 22+e) (ha : x.center (r+1)%3 = e) :
    total (digit x.env (tripleAtoms r b (3*b-12-e)) 2) 0 8 ≤ 2 := by
  let a := 3*b-12-e
  change (!(x.env (loss r b))).toNat + ((!(x.env (empty r b))).toNat +
    ((x.env (loss (r+1) (a+0))).toNat + ((x.env (loss (r+1) (a+1))).toNat +
    ((x.env (loss (r+1) (a+2))).toNat + ((x.env (empty (r+1) (a+0))).toNat +
    ((x.env (empty (r+1) (a+1))).toNat + ((x.env (empty (r+1) (a+2))).toNat + 0))))))) ≤ 2
  have ht : r+1 < 9 := by omega
  have hc : x.center r = x.center (r+1)/3 := x.center_three ht (by omega)
  have hp := x.height hr
  have hq := x.height ht
  have child (u : Nat) : x.index (r+1) (a+u) = 3*x.index r b + u := by
    unfold index a
    omega
  have hd : denom r ∈ [3,6,9,12,18,36] := by
    have hf : ∀ r : Fin 9, r.val%3 ≠ 2 → denom r.val ∈ [3,6,9,12,18,36] := by
      decide +kernel
    exact hf ⟨r,hr⟩ hs
  have law := x.law (denom r) hd (x.index r b)
    (by change x.center r ≤ _; unfold index; omega)
    (by change _ ≤ x.center r + 2; unfold index; omega)
  unfold Nonexpanding at law
  have f₀ := x.flags hr (b := b) (by omega)
  have f₁ := x.flags ht (b := a+0) (by unfold a; omega)
  have f₂ := x.flags ht (b := a+1) (by unfold a; omega)
  have f₃ := x.flags ht (b := a+2) (by unfold a; omega)
  rw [child, Nat.add_zero (3*x.index r b)] at f₁
  rw [child] at f₂ f₃
  have := complement (x.env (loss r b))
  have := complement (x.env (empty r b))
  omega

private theorem triple_ok (hr : r < 9) (b : Nat) (he : e < 3) (j : Nat) :
    Holds x.env (triple r b e j) := by
  unfold triple
  split
  · rename_i h
    rw [holds_union,holds_neg,x.val_clk (by omega) (Or.inr rfl) he,decide_eq_false_iff_not]
    by_cases hc : x.center (r+1)%3 = e
    · exact Or.inr (atMostTwo_ok (x.triple_sum hr h.1 he h.2.2.1 h.2.2.2 hc) _)
    · exact Or.inl hc
  · exact holds_top

private theorem basic_ok (j : Nat) : Holds x.env (basic j) := by
  have h₀ : x.center 8 = x.n := by rw [center,show denom 8 = 1 by decide,Nat.div_one]
  unfold basic
  split
  · exact holds_neg.mpr x.val_blank
  split
  · rw [holds_pos,x.val_p (by decide) (by decide),trueBit,decide_eq_true_eq,heap,h₀,
      Nat.add_sub_cancel]
    exact x.current
  · rw [holds_neg,x.val_p (by decide) (by decide),trueBit,decide_eq_false_iff_not,heap,h₀,
      show 5*x.n+29-34 = 5*x.n-5 by omega]
    exact x.previous

private theorem part_ok (k i j : Nat) : Holds x.env (part k i j) := by
  unfold part
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok _ _
  split
  · exact x.basic_ok _
  split
  · split
    · exact exactlyTwo_ok (x.block_sum (by omega) (by omega)) _
    · exact holds_top
  split
  · exact x.triple_ok (by omega) _ (by omega) _
  · exact holds_top

theorem input_ok (u : Nat) : Holds x.env (input u) := x.part_ok _ _ _

end IMark.Long.Rank.Phase14.Balance.Witness
