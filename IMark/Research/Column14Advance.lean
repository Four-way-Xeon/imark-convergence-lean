import IMark.Research.Later

/-!
# A strictly later win on a different progression

For subtractions 1 and 4 a winning heap x = 30*n+16 has three
possible losing moves. Each possibility forces a later win among a
short list of affine forms. All the arguments below are instances of
the ordinary game rules. There is no initial segment to discard.

The later win is 1 modulo 10. Its lower bound is 3*x+3 and its
upper bound is 18*x-7. This transfer by itself cannot be iterated
because the two progressions are disjoint.
-/

namespace IMark.Long.Column14

open Later

private theorem source3 (n : Nat) (z : P 1 4 n 15 8)
    (h0 : P 1 4 n 90 51)
    (h1 : P 1 4 n 180 101) : False := by
  have := d2 1 4 n 15 8 (by decide)
  have := d2 1 4 n 90 48 (by decide)
  have := d3 1 4 n 15 8 (by decide)
  have := d3 1 4 n 30 13 (by decide)
  have := d3 1 4 n 30 17 (by decide)
  have := r1 1 4 n 30 17 (by decide)
  have := r1 1 4 n 90 43 (by decide)
  have := r1 1 4 n 90 47 (by decide)
  have := r1 1 4 n 180 97 (by decide)
  have := r2 1 4 n 180 98 (by decide)
  have := r2 1 4 n 180 100 (by decide)
  have := r6 1 4 n 90 48 (by decide)
  have := su 1 4 n 90 43 (by decide)
  have := su 1 4 n 90 48 (by decide)
  have := su 1 4 n 90 50 (by decide)
  have := su 1 4 n 180 93 (by decide)
  have := su 1 4 n 180 98 (by decide)
  have := su 1 4 n 180 100 (by decide)
  have := sv 1 4 n 90 42 (by decide)
  have := sv 1 4 n 90 47 (by decide)
  have := sv 1 4 n 180 97 (by decide)
  grind only

private theorem source6 (n : Nat) (z : P 1 4 n 30 15)
    (h0 : P 1 4 n 180 81)
    (h1 : P 1 4 n 180 141)
    (h2 : P 1 4 n 270 201)
    (h3 : P 1 4 n 360 281) : False := by
  have := d2 1 4 n 10 6 (by decide)
  have := d2 1 4 n 30 15 (by decide)
  have := d2 1 4 n 30 20 (by decide)
  have := d2 1 4 n 30 22 (by decide)
  have := d2 1 4 n 30 23 (by decide)
  have := d2 1 4 n 90 48 (by decide)
  have := d2 1 4 n 90 53 (by decide)
  have := d2 1 4 n 90 63 (by decide)
  have := d2 1 4 n 180 138 (by decide)
  have := d3 1 4 n 15 10 (by decide)
  have := d3 1 4 n 30 15 (by decide)
  have := d3 1 4 n 30 17 (by decide)
  have := d3 1 4 n 30 21 (by decide)
  have := d3 1 4 n 30 22 (by decide)
  have := d3 1 4 n 30 23 (by decide)
  have := d3 1 4 n 60 27 (by decide)
  have := d3 1 4 n 60 31 (by decide)
  have := d3 1 4 n 60 41 (by decide)
  have := d3 1 4 n 60 43 (by decide)
  have := d3 1 4 n 60 47 (by decide)
  have := d3 1 4 n 90 67 (by decide)
  have := r1 1 4 n 30 23 (by decide)
  have := r1 1 4 n 60 31 (by decide)
  have := r1 1 4 n 60 41 (by decide)
  have := r1 1 4 n 60 47 (by decide)
  have := r1 1 4 n 90 49 (by decide)
  have := r1 1 4 n 90 53 (by decide)
  have := r1 1 4 n 90 55 (by decide)
  have := r1 1 4 n 90 59 (by decide)
  have := r1 1 4 n 90 67 (by decide)
  have := r1 1 4 n 180 97 (by decide)
  have := r1 1 4 n 180 107 (by decide)
  have := r1 1 4 n 180 127 (by decide)
  have := r1 1 4 n 180 133 (by decide)
  have := r1 1 4 n 180 137 (by decide)
  have := r1 1 4 n 360 277 (by decide)
  have := r2 1 4 n 30 20 (by decide)
  have := r2 1 4 n 90 62 (by decide)
  have := r2 1 4 n 180 112 (by decide)
  have := r2 1 4 n 180 122 (by decide)
  have := r2 1 4 n 360 278 (by decide)
  have := r2 1 4 n 360 280 (by decide)
  have := r3 1 4 n 60 39 (by decide)
  have := r3 1 4 n 60 45 (by decide)
  have := r3 1 4 n 90 57 (by decide)
  have := r3 1 4 n 180 117 (by decide)
  have := r6 1 4 n 30 18 (by decide)
  have := r6 1 4 n 60 36 (by decide)
  have := r6 1 4 n 60 42 (by decide)
  have := r6 1 4 n 90 54 (by decide)
  have := r6 1 4 n 90 60 (by decide)
  have := r6 1 4 n 180 102 (by decide)
  have := r6 1 4 n 180 132 (by decide)
  have := r6 1 4 n 180 138 (by decide)
  have := su 1 4 n 15 9 (by decide)
  have := su 1 4 n 20 12 (by decide)
  have := su 1 4 n 20 14 (by decide)
  have := su 1 4 n 30 14 (by decide)
  have := su 1 4 n 30 15 (by decide)
  have := su 1 4 n 60 31 (by decide)
  have := su 1 4 n 60 36 (by decide)
  have := su 1 4 n 60 37 (by decide)
  have := su 1 4 n 60 38 (by decide)
  have := su 1 4 n 60 45 (by decide)
  have := su 1 4 n 90 49 (by decide)
  have := su 1 4 n 90 54 (by decide)
  have := su 1 4 n 90 55 (by decide)
  have := su 1 4 n 90 57 (by decide)
  have := su 1 4 n 90 60 (by decide)
  have := su 1 4 n 90 62 (by decide)
  have := su 1 4 n 180 97 (by decide)
  have := su 1 4 n 180 102 (by decide)
  have := su 1 4 n 180 107 (by decide)
  have := su 1 4 n 180 112 (by decide)
  have := su 1 4 n 180 117 (by decide)
  have := su 1 4 n 180 122 (by decide)
  have := su 1 4 n 180 127 (by decide)
  have := su 1 4 n 180 132 (by decide)
  have := su 1 4 n 180 133 (by decide)
  have := su 1 4 n 180 138 (by decide)
  have := su 1 4 n 180 140 (by decide)
  have := su 1 4 n 360 273 (by decide)
  have := su 1 4 n 360 278 (by decide)
  have := su 1 4 n 360 280 (by decide)
  have := sv 1 4 n 30 15 (by decide)
  have := sv 1 4 n 30 18 (by decide)
  have := sv 1 4 n 45 27 (by decide)
  have := sv 1 4 n 60 31 (by decide)
  have := sv 1 4 n 60 34 (by decide)
  have := sv 1 4 n 60 36 (by decide)
  have := sv 1 4 n 60 39 (by decide)
  have := sv 1 4 n 60 42 (by decide)
  have := sv 1 4 n 90 48 (by decide)
  have := sv 1 4 n 90 49 (by decide)
  have := sv 1 4 n 90 54 (by decide)
  have := sv 1 4 n 90 59 (by decide)
  have := sv 1 4 n 180 97 (by decide)
  have := sv 1 4 n 180 107 (by decide)
  have := sv 1 4 n 180 112 (by decide)
  have := sv 1 4 n 180 117 (by decide)
  have := sv 1 4 n 180 127 (by decide)
  have := sv 1 4 n 180 132 (by decide)
  have := sv 1 4 n 180 137 (by decide)
  have := sv 1 4 n 360 277 (by decide)
  grind only

private theorem source9 (n : Nat) (z : P 1 4 n 30 12)
    (h0 : P 1 4 n 270 111)
    (h1 : P 1 4 n 360 141)
    (h2 : P 1 4 n 360 151)
    (h3 : P 1 4 n 540 201) : False := by
  have := d2 1 4 n 30 12 (by decide)
  have := d2 1 4 n 60 22 (by decide)
  have := d2 1 4 n 60 23 (by decide)
  have := d2 1 4 n 60 25 (by decide)
  have := d2 1 4 n 90 33 (by decide)
  have := d2 1 4 n 180 63 (by decide)
  have := d2 1 4 n 180 68 (by decide)
  have := d2 1 4 n 180 73 (by decide)
  have := d3 1 4 n 30 12 (by decide)
  have := d3 1 4 n 60 21 (by decide)
  have := d3 1 4 n 60 25 (by decide)
  have := d3 1 4 n 90 37 (by decide)
  have := d3 1 4 n 120 41 (by decide)
  have := d3 1 4 n 120 47 (by decide)
  have := d3 1 4 n 120 48 (by decide)
  have := d3 1 4 n 180 67 (by decide)
  have := r1 1 4 n 60 23 (by decide)
  have := r1 1 4 n 60 25 (by decide)
  have := r1 1 4 n 90 37 (by decide)
  have := r1 1 4 n 180 67 (by decide)
  have := r1 1 4 n 180 73 (by decide)
  have := r1 1 4 n 360 127 (by decide)
  have := r1 1 4 n 360 137 (by decide)
  have := r1 1 4 n 360 143 (by decide)
  have := r2 1 4 n 60 22 (by decide)
  have := r2 1 4 n 180 68 (by decide)
  have := r2 1 4 n 360 148 (by decide)
  have := r3 1 4 n 120 45 (by decide)
  have := r3 1 4 n 360 135 (by decide)
  have := r3 1 4 n 360 147 (by decide)
  have := r6 1 4 n 120 48 (by decide)
  have := r6 1 4 n 360 138 (by decide)
  have := r6 1 4 n 360 150 (by decide)
  have := su 1 4 n 30 11 (by decide)
  have := su 1 4 n 40 15 (by decide)
  have := su 1 4 n 60 18 (by decide)
  have := su 1 4 n 90 33 (by decide)
  have := su 1 4 n 180 63 (by decide)
  have := su 1 4 n 180 68 (by decide)
  have := su 1 4 n 180 73 (by decide)
  have := su 1 4 n 360 133 (by decide)
  have := su 1 4 n 360 138 (by decide)
  have := su 1 4 n 360 141 (by decide)
  have := su 1 4 n 360 143 (by decide)
  have := su 1 4 n 360 148 (by decide)
  have := su 1 4 n 360 150 (by decide)
  have := sv 1 4 n 120 45 (by decide)
  have := sv 1 4 n 180 68 (by decide)
  have := sv 1 4 n 360 127 (by decide)
  have := sv 1 4 n 360 135 (by decide)
  have := sv 1 4 n 360 137 (by decide)
  have := sv 1 4 n 360 147 (by decide)
  grind only

/-- Ten possible successors of a winning heap 30*n+16. -/
def successors (n : Nat) : List Nat :=
  [90*n+51, 180*n+101, 180*n+81, 180*n+141, 270*n+201, 360*n+281,
   270*n+111, 360*n+141, 360*n+151, 540*n+201]

theorem advance {n : Nat} (win : value 1 4 (30*n+16) ≠ 0) :
    ∃ y, y ∈ successors n ∧ value 1 4 y ≠ 0 := by
  apply Classical.byContradiction
  intro miss
  have all (y : Nat) (hy : y ∈ successors n) : value 1 4 y = 0 :=
    Classical.byContradiction fun no => miss ⟨y,hy,no⟩
  rcases r2 1 4 n 30 16 (by decide) with z|z|z|z
  · exact win z
  · exact source6 n z
      (all (180*n+81) (by simp [successors]))
      (all (180*n+141) (by simp [successors]))
      (all (270*n+201) (by simp [successors]))
      (all (360*n+281) (by simp [successors]))
  · exact source9 n z
      (all (270*n+111) (by simp [successors]))
      (all (360*n+141) (by simp [successors]))
      (all (360*n+151) (by simp [successors]))
      (all (540*n+201) (by simp [successors]))
  · exact source3 n z
      (all (90*n+51) (by simp [successors]))
      (all (180*n+101) (by simp [successors]))

theorem advance_bounds {x n : Nat} (eq : x = 30*n+16) (win : value 1 4 x ≠ 0) :
    ∃ y, 3*x+3 ≤ y ∧ y ≤ 18*x-7 ∧ y%10 = 1 ∧ ¬ x ∣ y ∧ value 1 4 y ≠ 0 := by
  obtain ⟨y,hy,hz⟩ := advance (eq ▸ win : value 1 4 (30*n+16) ≠ 0)
  simp [successors] at hy
  refine ⟨y,by omega,by omega,by omega,?_,hz⟩
  exact fun dvd => (show ¬ 2 ∣ y by omega) (Nat.dvd_trans (by omega : 2 ∣ x) dvd)

end IMark.Long.Column14
