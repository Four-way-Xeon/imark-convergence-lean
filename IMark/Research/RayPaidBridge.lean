import IMark.Research.RayPaidRows
import IMark.Research.RayPaidBook

/-!
# From true block counts to every premise of the resolution certificate
-/

namespace IMark.Long.Rank.Phase14.Paid

open Density Transfer.Check
open Balance (p clk except yes)

private theorem omitted {f : Env} {g : Nat → Nat} {j m : Nat}
    (none : ¬Holds f (except g 0 j m)) :
    total (fun i => (f (g i)).toNat) 0 m ≤ if j < m then 1 else 0 := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [except,holds_union,not_or] at none
    have prev := ih none.2
    rw [total_add,Nat.zero_add,total,total,Nat.add_zero]
    by_cases same : m=j
    · have cap : (f (g m)).toNat ≤ 1 := by cases f (g m) <;> decide
      split at prev <;> split <;> omega
    have hit := none.1
    rw [ite_eq_right same,yes,ite_eq_right (by omega),holds_pos] at hit
    have clear : f (g m)=false := by simp_all
    rw [clear,Bool.toNat_false]
    split at prev <;> split <;> omega

namespace Witness

variable (x : Witness) {r i b : Nat}

private theorem zero_val (hr : r < 9) (hb : b < 22) (hi : i < 5) :
    (x.env (seven r b i)).toNat=mark 1 4 (5*x.index r b-1+i) := by
  have := x.height hr
  have eq : x.heap r (13+5*b+i)=5*x.index r b-1+i := by unfold heap index;omega
  rw [seven,ite_eq_left hi,x.val_p hr (by omega),trueBit,eq,mark_eq]

private theorem pair_count (hr : r < 9) (hb : b < 22) :
    2 ≤ total (fun i => (x.env (seven r b i)).toNat) 0 7 := by
  have ht := x.height hr
  have first : x.env (seven r b 5)=decide (Single (5*x.index r b-7)) := by
    change x.env (singleAt r (3+5*b))=_
    rw [x.val_single hr (by omega),
      show x.heap r (3+5*b+4)=5*x.index r b-7 by unfold heap index;omega]
  have second : x.env (seven r b 6)=decide (Single (10*x.index r b-12)) :=
    x.val_twice hr (by omega)
  have good : Enough (x.index r b) := x.law r hr b hb
  unfold Enough window count at good
  simp only [total,Nat.add_zero,Nat.reduceAdd,
    show 5*x.index r b-1+1+1=5*x.index r b-1+2 by omega,
    show 5*x.index r b-1+2+1=5*x.index r b-1+3 by omega,
    show 5*x.index r b-1+3+1=5*x.index r b-1+4 by omega] at good ⊢
  rw [x.zero_val hr hb (by decide : 0 < 5),x.zero_val hr hb (by decide : 1 < 5),
    x.zero_val hr hb (by decide : 2 < 5),x.zero_val hr hb (by decide : 3 < 5),
    x.zero_val hr hb (by decide : 4 < 5),first,second,Nat.add_zero]
  omega

private theorem block_ok (hr : r < 9) (b j : Nat) : Holds x.env (block r b j) := by
  unfold block
  split
  · exact holds_top
  rename_i size
  have hb : b < 22 := by omega
  split
  · apply Classical.byContradiction
    intro no
    have := omitted no
    have := x.pair_count hr hb
    split at * <;> omega
  split
  · rw [holds_union,holds_neg,holds_pos,x.val_twice hr (by omega),
      x.val_clk hr (.inr rfl) (by omega),decide_eq_true_eq]
    by_cases e : Single (10*x.index r b-12)
    · have ht := x.height hr
      have := e.1
      unfold index at this
      right;omega
    simp [e]
  exact x.tie_ok hr hb _

private theorem basic_ok (j : Nat) : Holds x.env (basic j) := by
  have large := x.large
  have base : x.center 5=x.n := by
    change 2*x.n/2=x.n
    omega
  have twice : x.center 8=2*x.n := by
    change 2*x.n/1=2*x.n
    omega
  unfold basic
  split
  · rw [holds_pos,x.val_p (by decide) (by decide),trueBit,decide_eq_true_eq,heap,base,
      Nat.add_sub_cancel]
    exact x.current
  split
  · rw [holds_neg,x.val_p (by decide) (by decide),trueBit,decide_eq_false_iff_not,heap,base,
      show 5*x.n+59-64=5*x.n-5 by omega]
    exact x.previous
  rw [holds_pos,x.val_clk (by decide) (.inl rfl) (by decide),decide_eq_true_eq,twice]
  omega

theorem input_ok (j : Nat) : Holds x.env (input j) := by
  unfold input part
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok _ _
  split
  · exact x.basic_ok _
  split
  · exact x.block_ok (by omega) _ _
  exact holds_top

end Witness

theorem no_onset (n : Nat) (large : 270 ≤ n) (test : Around n)
    (current : value 1 4 (5*n)=0) : value 1 4 (5*n-5)=0 := by
  apply Classical.byContradiction
  intro prev
  let x : Witness := ⟨n,large,test,current,prev⟩
  exact impossible x.input_ok

end IMark.Long.Rank.Phase14.Paid
