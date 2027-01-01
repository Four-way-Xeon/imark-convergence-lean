import IMark.Research.Transfer14TwelveBook
import IMark.Research.Transfer14TwelveModel
import IMark.Research.FlankCounts

/-!
# Sampling every twelfth heap in the (2,3) game

Eighty-one consecutive nonzero samples, centred at index 18h, make
one pair of residue classes disappear from the preceding eighteen
heaps on the index scale. Any missing pair stays missing for the next
eighteen heaps. The pair is defined in absolute coordinates and can
therefore be kept fixed through an arbitrarily long interval.

Under a paper bound c, every c+152 consecutive samples contain a zero.
In particular arbitrarily long gaps among the multiples of twelve
would disprove uniform convergence.
-/

namespace IMark.Long.Train.Twelve

open Tracks Density

variable {A B c h t r q base : Nat}

/-- A pair of residues centred at r has no zeros on the inclusive interval. -/
def Miss (A B r : Nat) : Prop :=
  ∀ x, A ≤ x → x ≤ B → flank 1 x r → value 2 3 x ≠ 0

private theorem shift (hh : 10 ≤ h) (hb : 486 ≤ base)
    (eq : (q+18*h+1)%5 = r%5) :
    ¬ Hit h base q 18 ↔ Miss (18*h+base-504) (18*h+base-504+17) r := by
  have rel (x k : Nat) (e : x+504 = 18*h+(base+k)) :
      flank 1 (base+k) q ↔ flank 1 x r := by
    unfold flank
    omega
  constructor
  · intro no x l u pair z
    let k := x-(18*h+base-504)
    have e : x+504 = 18*h+(base+k) := by unfold k; omega
    exact no ⟨k,by omega,(rel x k e).mpr pair,by rwa [← e,Nat.add_sub_cancel]⟩
  rintro no ⟨k,hk,pair,z⟩
  exact no _ (by omega) (by omega) ((rel _ k (by omega)).mp pair) z

/-- A dry sample window forces some pair to be missed on its left. -/
theorem left (hh : 10 ≤ h) (dry : Dry (18*h-40) (18*h+40)) :
    ∃ r, r < 5 ∧ Miss (18*h-18) (18*h-1) r := by
  apply Classical.byContradiction
  intro no
  have bad (q : Nat) (_ : q < 5) : Hit h 486 q 18 := by
    apply Classical.byContradiction
    intro hn
    let r := (q+18*h+1)%5
    have m := (shift (r := r) hh (by decide : 486 ≤ 486) (by unfold r; omega)).mp hn
    rw [show 18*h+486-504 = 18*h-18 by omega,show 18*h-18+17 = 18*h-1 by omega] at m
    exact no ⟨r,by unfold r; omega,m⟩
  exact impossible (Fault.models ⟨h,hh,dry,0,by decide,by simp only [ite_true]; exact bad⟩)

/-- Every missing pair, with its absolute residues unchanged, crosses the centre. -/
theorem transfer (hh : 10 ≤ h) (dry : Dry (18*h-40) (18*h+40))
    (missing : Miss (18*h-18) (18*h-1) r) : Miss (18*h) (18*h+17) r := by
  let q := (r+4*(18*h+1))%5
  have eq : (q+18*h+1)%5 = r%5 := by unfold q; omega
  have l : ¬ Hit h 486 q 18 := by
    apply (shift hh (by decide) eq).mpr
    rwa [show 18*h+486-504 = 18*h-18 by omega,show 18*h-18+17 = 18*h-1 by omega]
  have u : ¬ Hit h 504 q 18 := by
    intro hit
    exact impossible (Fault.models ⟨h,hh,dry,q+1,by unfold q; omega,by
      rw [ite_eq_right (by omega),Nat.add_sub_cancel]
      exact ⟨l,hit⟩⟩)
  simpa using (shift hh (by decide) eq).mp u

/-- Consecutive aligned tests keep a single pair missing on their whole union. -/
theorem transport (hh : 10 ≤ h) (dry : Dry (18*h-40) (18*(h+t)+40)) :
    ∃ r, r < 5 ∧ Miss (18*h-18) (18*(h+t)+17) r := by
  obtain ⟨r,hr,first⟩ := left hh (fun i l u => dry i l (by omega))
  refine ⟨r,hr,?_⟩
  induction t with
  | zero =>
    have next := transfer hh dry first
    intro x l u
    by_cases e : x < 18*h
    · exact first x l (by omega)
    exact next x (by omega) (by omega)
  | succ t ih =>
    have prev := ih (fun i l u => dry i l (by omega))
    have next := transfer (h := h+t+1) (r := r) (by omega)
      (fun i l u => dry i (by omega) (by omega))
      (fun x l u => prev x (by omega) (by omega))
    intro x l u
    by_cases e : x < 18*(h+t+1)
    · exact prev x l (by omega)
    exact next x (by omega) (by omega)

/-- The absolute positions of a dry run determine a lower bound on c. -/
theorem lower (hc : PaperBound 2 3 c) (hh : 10 ≤ h)
    (dry : Dry (18*h-40) (18*(h+t)+40)) : 18*t < c+37 := by
  obtain ⟨r,_,m⟩ := transport hh dry
  by_cases e : 18*t < c+37
  · exact e
  obtain ⟨x,l,u,pair,z⟩ := FlankCounts.pair23 hc (A := 18*h-18)
    (B := 18*(h+t)+17) (by omega) r
  exact (m x l u pair z).elim

private theorem opening : value 2 3 (12*55) = 0 ∧ value 2 3 (12*123) = 0 := by
  have ok := Sparse.base_sound (u := 2) (v := 3) (n := 1477)
    (x := 0x18c4630863118623188c318c61186218c46188c61186218c4618c23118c218862318c6318c231862308c6118620c62318c318c6230c62188c318c6230c62318831886230863188c318c6230c62318c318621886318c6230862188c631846308c6318c631846318c6118622318c318c6230c6318621886318c6318c6230c6188c6318c62188c6230c631862188631886318c6218862188c62318863118620c61886231886230c631862308c6118c31886230c606318c6230863)
    (by decide) (by decide) (by decide +kernel)
  exact ⟨(ok 660 (by decide)).mp (by decide +kernel),
    (ok 1476 (by decide)).mp (by decide +kernel)⟩

/-- A run of at least 98 dry samples leaves a single pair missing after
trimming 39 positions from the left and 40 from the right. -/
theorem dry_pair (hw : A+97 ≤ B) (dry : Dry A B) :
    ∃ r, r < 5 ∧ Miss (A+39) (B-40) r := by
  have high : 123 < A := by
    by_cases e : A ≤ 55
    · exact (dry 55 e (by omega) opening.1).elim
    by_cases u : A ≤ 123
    · exact (dry 123 u (by omega) opening.2).elim
    omega
  let h := (A+57)/18
  let t := (B-40)/18-h
  have hl : 10 ≤ h := by unfold h; omega
  have lo : A+40 ≤ 18*h ∧ 18*h ≤ A+57 := by unfold h; omega
  have hi : 18*(h+t)+40 ≤ B ∧ B ≤ 18*(h+t)+57 := by unfold t; omega
  obtain ⟨r,hr,missing⟩ := transport (t := t) hl
    (fun i l u => dry i (by omega) (by omega))
  exact ⟨r,hr,fun x l u => missing x (by omega) (by omega)⟩

/-- A common hitting bound for the five pairs gives one for the samples.
This implication uses no synchronization hypothesis. -/
theorem of_pairs {K : Nat}
    (pairs : ∀ a r, ∃ x, a ≤ x ∧ x ≤ a+K ∧ flank 1 x r ∧ value 2 3 x = 0)
    (hw : A+max K 18+79 ≤ B) :
    ∃ i, A ≤ i ∧ i ≤ B ∧ value 2 3 (12*i) = 0 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,_,missing⟩ := dry_pair (A := A) (B := B) (by omega)
    (fun i l u z => no ⟨i,l,u,z⟩)
  obtain ⟨x,l,u,pair,z⟩ := pairs (A+39) r
  exact missing x l (by omega) pair z

/-- Indices are counted in multiples of twelve. No lower cutoff is needed. -/
theorem gap (hc : PaperBound 2 3 c) (hw : A+c+151 ≤ B) :
    ∃ i, A ≤ i ∧ i ≤ B ∧ value 2 3 (12*i) = 0 := by
  apply of_pairs (K := c+72) _ (by omega)
  exact fun a r => FlankCounts.pair23 hc (by omega) r

theorem count (hc : PaperBound 2 3 c) (A N : Nat) :
    N/(c+152) ≤ total (fun i => mark 2 3 (12*i)) A N := by
  apply FlankCounts.blocks
  intro a
  obtain ⟨i,l,u,z⟩ := gap hc (A := a) (B := a+c+151) (by omega)
  exact ⟨i,l,by omega,mark_iff.mpr z⟩

theorem no_bound (gaps : ∀ L, ∃ A, Dry A (A+L)) : ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  obtain ⟨A,d⟩ := gaps (c+151)
  obtain ⟨i,l,u,z⟩ := gap hc (A := A) (B := A+(c+151)) (by omega)
  exact d i l u z

end IMark.Long.Train.Twelve
