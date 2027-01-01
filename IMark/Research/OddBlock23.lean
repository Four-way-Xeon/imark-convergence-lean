import IMark.Research.OddBlock23Bridge
import IMark.Research.OddBlock23Book
import IMark.Research.PredecessorBounds

/-!
# Pointwise convergence detected by single-zero blocks

Away from six exceptional residues, a late deficient block either
contains exactly one losing heap or forces another block with exactly
one. This gives a parity test on five consecutive heaps, and an
explicit window in which the test succeeds under pointwise convergence.
-/

namespace IMark.Long.OddBlock23

open Density Rank RaySupport

variable {m B : Nat}

def Single (n : Nat) : Prop := ¬ Special n ∧ window 2 3 (5*n-1) = 1

theorem fill (hm : 36*(B+20) ≤ m)
    (h : ∀ n, B ≤ n → n ≤ m+7 → ¬ Single n) (off : ¬ Special m) :
    window 2 3 (5*m-1) = 2 := by
  have no (n : Nat) (lo : B ≤ n) (hi : n ≤ m+7) (ns : ¬ Special n) :
      window 2 3 (5*n-1) ≠ 1 := fun one => h n lo hi ⟨ns,one⟩
  have neq := no m (by omega) (by omega) off
  have cap := (window_info (.inr ⟨rfl,rfl⟩ : Row 2 3) (5*m-1)).1
  apply Classical.byContradiction
  intro miss
  let x : Local.Witness := ⟨B,m,no,hm,by omega,off⟩
  exact Local.impossible x.models

def threshold (B : Nat) := 72*(36*(B+20)+20)

theorem trigger (hm : threshold B ≤ m) (hz : value 2 3 (5*m) = 0) :
    ∃ n, B ≤ n ∧ n ≤ 6*m+14 ∧ Single n := by
  unfold threshold at hm
  obtain ⟨j,lo,hi,ns,lt⟩ := RaySupport.trigger (by omega) hz
  apply Classical.byContradiction
  intro no
  have eq := fill (B := B) (by omega : 36*(B+20) ≤ j)
    (fun n l h a => no ⟨n,l,by omega,a⟩) ns
  omega

theorem frequent (pw : Pointwise 2 3) (B : Nat) :
    ∃ n, B ≤ n ∧ n ≤ 144*threshold B+812 ∧ Single n := by
  obtain ⟨_,lo,hi,⟨m,rfl⟩,hz⟩ := (Predecessor.window23 (5*threshold B)).mp
    (Phase23.pointwise_iff.mp pw _)
  obtain ⟨n,l,h,s⟩ := trigger (B := B) (by omega) hz
  exact ⟨n,l,by unfold threshold at *; omega,s⟩

theorem single_iff :
    Pointwise 2 3 ↔ ∀ B, ∃ n, B ≤ n ∧ Single n := by
  constructor
  · intro pw B
    obtain ⟨n,l,_,h⟩ := frequent pw B
    exact ⟨n,l,h⟩
  intro many
  apply RaySupport.pointwise_iff.mpr
  intro B
  obtain ⟨n,l,ns,one⟩ := many B
  exact ⟨n,l,ns,by omega⟩

theorem odd_iff :
    Pointwise 2 3 ↔ ∀ B, ∃ n, B ≤ n ∧ n ≤ 144*threshold B+812 ∧
      ¬ Special n ∧ window 2 3 (5*n-1) % 2 = 1 := by
  constructor
  · intro pw B
    obtain ⟨n,l,h,ns,one⟩ := frequent pw B
    exact ⟨n,l,h,ns,by omega⟩
  intro many
  apply single_iff.mpr
  intro B
  obtain ⟨n,l,_,ns,odd⟩ := many B
  have cap := (window_info (.inr ⟨rfl,rfl⟩ : Row 2 3) (5*n-1)).1
  exact ⟨n,l,ns,by omega⟩

end IMark.Long.OddBlock23
