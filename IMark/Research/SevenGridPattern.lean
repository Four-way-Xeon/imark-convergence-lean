import IMark.Research.PlusSeven14Grid
import IMark.Research.SparseGenerate

/-!
# Sharpness of the five-point multiplicative cover

All 31 nonempty patterns occur. Each witness is read from a checked
sparse prefix and its quotient rows in the actual game.
-/

namespace IMark.Long.SevenGrid

open Sparse

def Pattern (a b c d e : Bool) :=
  ∃ x, 0 < x ∧ Z (18*x) ∧ (Z (12*x+7) ↔ a) ∧ (Z (18*x+7) ↔ b) ∧
    (Z (24*x+7) ↔ c) ∧ (Z (36*x+7) ↔ d) ∧ (Z (72*x+7) ↔ e)

private def rows (i : Fin 5) : List Line :=
  match i.val with
  | 0 => (sparse% 1 4 from 390240 length 120 seeds 0,0).1
  | 1 => (sparse% 1 4 from 456336 length 120 seeds 0,0).1
  | 2 => (sparse% 1 4 from 248400 length 120 seeds 0,0).1
  | 3 => (sparse% 1 4 from 259920 length 120 seeds 0,0).1
  | _ => (sparse% 1 4 from 4766112 length 120 seeds 0,0).1

private def index (x : Nat) : Fin 5 :=
  if x = 2710 then 0 else if x = 3169 then 1 else if x = 1725 then 2 else
  if x = 1805 then 3 else 4

private def seen (i : Fin 5) (y : Nat) (b : Bool) :=
  decide (∃ j : Fin (rows i).length, let p := Sparse.get (rows i) j.val
    p.start ≤ y ∧ y-p.start < p.size ∧ p.bits.testBit (y-p.start) = b)

set_option maxHeartbeats 4000000 in
private theorem good : ∀ i : Fin 5, Sparse.checked 1 4 (rows i)=true := by decide +kernel

private theorem read {i : Fin 5} {y : Nat} {b : Bool} (h : seen i y b) : Z y ↔ b := by
  unfold seen at h
  obtain ⟨j,l,r,q⟩ := of_decide_eq_true h
  have p := checked_sound (by decide) (by decide) (good i) j.val _ r
  rw [Nat.add_sub_cancel' l,q] at p
  exact p.symm

private def sampleAt (a b c d e : Bool) : Nat :=
  [0,2710,21,174,385,3169,365,41,6,46,465,434,22,34,57,70,
    1725,64,38,26,330,1805,33098,285,134,15,90,326,170,189,65,135][
      16*a.toNat+8*b.toNat+4*c.toNat+2*d.toNat+e.toNat]?.getD 0

set_option maxHeartbeats 4000000 in
private theorem samples :
    ∀ a b c d e : Bool, a ∨ b ∨ c ∨ d ∨ e →
      let x := sampleAt a b c d e
      let i := index x
      0 < x ∧ seen i (18*x) true ∧ seen i (12*x+7) a ∧ seen i (18*x+7) b ∧
        seen i (24*x+7) c ∧ seen i (36*x+7) d ∧ seen i (72*x+7) e := by decide +kernel

theorem exact_pattern (a b c d e : Bool) : Pattern a b c d e ↔ a ∨ b ∨ c ∨ d ∨ e := by
  constructor
  · rintro ⟨x,pos,z,ha,hb,hc,hd,he⟩
    rw [← ha,← hb,← hc,← hd,← he]
    exact five pos z
  · intro h
    obtain ⟨l,z,ha,hb,hc,hd,he⟩ := samples a b c d e h
    exact ⟨_,l,(read z).mpr rfl,read ha,read hb,read hc,read hd,read he⟩

end IMark.Long.SevenGrid
