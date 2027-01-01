import IMark.Research.ShortCounts
import IMark.Research.Sparse
import Lean.Elab.Term

/-!
# Exact widths forcing three genuine losing positions

The starts 566 and 486153 show that neither width can be decreased.
For the two counterexamples we generate packed prefixes, verify every
outcome using Sparse.base_sound, and count the requested bits.
-/

namespace IMark.Long.ShortCounts

open Density Sparse

private def pack (x : Array Bool) (i : Nat) : Nat → Nat
  | 0 => if x[i]?.getD false then 1 else 0
  | k+1 =>
    if i ≥ x.size then 0
    else
      let w := 2^k
      pack x i k ||| (pack x (i+w) k <<< w)

private def generate (u v n : Nat) : Nat := Id.run do
  let mut x := Array.emptyWithCapacity n
  for i in [:n] do
    let h := i > 0 && ((i%2 == 0 && x[i/2]?.getD false) || (i%3 == 0 && x[i/3]?.getD false))
    x := x.push (!(h || (i ≥ u && x[i-u]?.getD false) || (i ≥ v && x[i-v]?.getD false)))
  return pack x 0 (n.log2+1)

open Lean in
private def chunks (x : Nat) : Nat → Expr
  | 0 => mkRawNatLit x
  | k+1 =>
    if x = 0 then mkRawNatLit 0 else
    let w := 4096 <<< k
    mkApp2 (mkConst ``Nat.lor) (chunks (x &&& ((1 <<< w)-1)) k)
      (mkApp2 (mkConst ``Nat.shiftLeft) (chunks (x >>> w) k) (mkRawNatLit w))

open Lean Elab.Term in
elab "short_prefix% " u:num v:num n:num : term => do
  return chunks (generate u.getNat v.getNat n.getNat) (n.getNat.log2+1-12)

private theorem count_of_prefix {u v a n m x : Nat} (h : Known u v ⟨0,m,x⟩)
    (le : a+n ≤ m) :
    count u v a n = total (fun i => (x.testBit i).toNat) a n := by
  unfold count
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e : x.testBit a = true ↔ value u v a = 0 := by
      simpa using h a (by change a < m; omega)
    rw [total,total,ih (by omega)]
    unfold mark
    cases b : x.testBit a <;> simp [← e, b]

private def first : Nat := short_prefix% 1 4 579
private def second : Nat := short_prefix% 2 3 486167

theorem example14 : count 1 4 566 13 = 2 := by
  have h := base_sound (by decide : 0 < 1) (by decide : 1 < 4)
    (by decide +kernel : baseOK 1 4 579 first = true)
  rw [count_of_prefix h (by decide)]
  decide +kernel

theorem example23 : count 2 3 486153 14 = 2 := by
  have h := base_sound (by decide : 0 < 2) (by decide : 2 < 3)
    (by decide +kernel : baseOK 2 3 486167 second = true)
  rw [count_of_prefix h (by decide)]
  decide +kernel

private theorem count_mono {u v a m n : Nat} (h : m ≤ n) :
    count u v a m ≤ count u v a n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold count
  rw [total_add]
  omega

theorem sharp14 (L : Nat) : (∀ a, 3 ≤ count 1 4 a L) ↔ 14 ≤ L := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro lt
    have hi := count_mono (u := 1) (v := 4) (a := 566) (show L ≤ 13 by omega)
    rw [example14] at hi
    exact Nat.not_le_of_lt (by decide : 2 < 3) (Nat.le_trans (h _) hi)
  exact fun le a => Nat.le_trans (fourteen a) (count_mono le)

theorem sharp23 (L : Nat) : (∀ a, 3 ≤ count 2 3 a L) ↔ 15 ≤ L := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro lt
    have hi := count_mono (u := 2) (v := 3) (a := 486153) (show L ≤ 14 by omega)
    rw [example23] at hi
    exact Nat.not_le_of_lt (by decide : 2 < 3) (Nat.le_trans (h _) hi)
  exact fun le a => Nat.le_trans (fifteen (Or.inr ⟨rfl,rfl⟩) a) (count_mono le)

end IMark.Long.ShortCounts
