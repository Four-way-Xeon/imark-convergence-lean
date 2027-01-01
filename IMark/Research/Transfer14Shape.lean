import IMark.Research.Transfer14ShapeBook
import IMark.Research.Transfer14ShapeModel
import IMark.Research.Transfer14Twelve

/-!
# A gap on multiples of twelve forces an exact period-five word

In the (2,3) game, trim fifty indices at either end of a run of at
least 105 nonzero samples at 12i. The zeros on the remaining interval
of indices i are exactly one pair of adjacent classes modulo five.
This gives a direct link to maximal upper Banach density.
-/

namespace IMark.Long.Train.Twelve.Shape

open Tracks Density

variable {A B b r x c : Nat}

/-- Every block of eighteen consecutive targets is covered by one test. -/
theorem fill (dry : Dry (18*b+1) (18*b+42)) (miss : Miss (18*b+20) (18*b+24) r) :
    Pattern 2 3 (18*b+14) (18*b+31) r := by
  intro x lo hi pair
  let q := (r+4*(18*b))%5
  have eq : (q+18*b)%5 = r%5 := by unfold q; omega
  let k := x-(18*b+14)
  have hk : k < 18 := by unfold k; omega
  have e : x = 18*b+(14+k) := by unfold k; omega
  apply Classical.byContradiction
  intro bad
  apply impossible (models (q := q) (b := b) (k := k) (by unfold q; omega)
    (fun t l u => dry _ (by omega) (by omega)) _ hk _ (by rwa [← e]))
  · intro t l u h
    exact miss _ (by omega) (by omega) (by unfold flank at *; omega)
  unfold flank at *
  omega

/-- The two occupied classes are prescribed, with no restrictions yet
stated about the three other classes. -/
theorem pattern (hw : A+100 ≤ B) (dry : Dry A B) :
    ∃ r, r < 5 ∧ Miss (A+39) (B-40) r ∧ Pattern 2 3 (A+50) (B-50) r := by
  obtain ⟨r,hr,m⟩ := dry_pair (by omega) dry
  refine ⟨r,hr,m,?_⟩
  intro x lo hi pair
  let b := (x-14)/18
  have e : 18*b+14 ≤ x ∧ x ≤ 18*b+31 := by unfold b; omega
  exact fill (b := b) (r := r) (fun i l u => dry i (by omega) (by omega))
    (fun i l u => m i (by omega) (by omega)) x e.1 e.2 pair

/-- An exact five-periodic word including all the nonzero positions. -/
theorem profile (hw : A+104 ≤ B) (dry : Dry A B) :
    ∃ r, r < 5 ∧ ∀ x, A+50 ≤ x → x ≤ B-50 → (value 2 3 x = 0 ↔ flank 2 x r) := by
  obtain ⟨r,hr,m,p⟩ := pattern (by omega) dry
  refine ⟨r,hr,fun x l u => ⟨?_,p x l u⟩⟩
  intro z
  have one : ¬ flank 1 x r := fun h => m x (by omega) (by omega) h z
  by_cases e : x%5 = r%5
  · by_cases a : A+52 ≤ x
    · exact (sub_u_ne (by decide) (by omega) z
        (p (x-2) (by omega) (by omega) (by unfold flank; omega))).elim
    exact (add_u_ne (by decide) z
      (p (x+2) (by omega) (by omega) (by unfold flank; omega))).elim
  unfold flank at *
  omega

/-- This improves the earlier c+152 bound using both occupied classes. -/
theorem gap (hc : PaperBound 2 3 c) (hw : A+c+135 ≤ B) :
    ∃ i, A ≤ i ∧ i ≤ B ∧ value 2 3 (12*i) = 0 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,p⟩ := pattern (A := A) (B := B) (by omega)
    (fun i l u z => no ⟨i,l,u,z⟩)
  have := Tracks.bound23 hc p
  omega

theorem count (hc : PaperBound 2 3 c) (A N : Nat) :
    N/(c+136) ≤ total (fun i => mark 2 3 (12*i)) A N := by
  apply FlankCounts.blocks
  intro a
  obtain ⟨i,l,u,z⟩ := gap hc (A := a) (B := a+c+135) (by omega)
  exact ⟨i,l,by omega,mark_iff.mpr z⟩

theorem arbitrarily_long (gaps : ∀ L, ∃ A, Dry A (A+L)) : ArbitrarilyLong 2 3 := by
  intro L
  obtain ⟨A,d⟩ := gaps (L+100)
  obtain ⟨r,_,_,p⟩ := pattern (by omega) d
  exact ⟨A+50,r,fun x l u => p x l (by omega)⟩

theorem maximal (gaps : ∀ L, ∃ A, Dry A (A+L)) : Maximal 2 3 :=
  maximal_of_patterns (.inr ⟨rfl,rfl⟩) (arbitrarily_long gaps)

end IMark.Long.Train.Twelve.Shape
