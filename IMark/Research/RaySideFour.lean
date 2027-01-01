import IMark.Research.RaySideLetters

/-!
# An exact four-letter test for the first starred game

On the exceptional branch, the late occurrences of the largest score
are exactly the heaps 10r-12 where r is a ray event. In particular
their support repeats under the affine map x ↦ 3x+24.
-/

namespace IMark.Long.Rank.Phase14.Tail

variable {n x b : Nat}

theorem six_of_four (size : 4 ≤ x) (high : value 1 4 x=4) : 6 ∣ x := by
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega)] at high
  have cap : List.range 4 ⊆ value 1 4 (x-4) :: value 1 4 (x-1) :: divValues 1 4 x := by
    intro i mem
    exact mem_of_lt_mex (Nat.lt_of_lt_of_eq (List.mem_range.mp mem) high.symm)
  have len := List.nodup_range.length_le_of_subset cap
  by_cases two : 2 ∣ x <;> by_cases three : 3 ∣ x <;>
    simp [divValues,divisions,show 0 < x by omega,two,three] at len <;> omega

theorem Law.nine (h : Law b) (size : 3*b ≤ n) (hit : event n) : 9 ∣ n := by
  obtain ⟨a,d⟩ := (h.triple _ (by omega)).mp hit
  have := ((h.triple _ (by omega)).mp d).1
  omega

/-- At 10n-12 an event gives the ordered follower list [0,1,3,2].
In its absence both exact quotient followers are zero. -/
theorem Law.four_at (h : Law b) (size : 600*b ≤ n) (dv : 3 ∣ n) :
    value 1 4 (10*n-12)=4 ↔ event n := by
  have := h.pos
  rw [six_rule (by omega) (by omega),show 10*n-12-4=5*(2*n-3)-1 by omega,
    show 10*n-12-1=5*(2*n-3)+2 by omega,h.two (by omega),
    show (10*n-12)/2=5*n-6 by omega,show (10*n-12)/3=5*(2*(n/3)-1)+1 by omega]
  by_cases yes : event n
  · have mul := h.nine (by omega) yes
    have z : left (2*n-3) := (h.left_rule _ (by omega)).mpr
      ⟨fun hit => by have := h.nine (by omega) hit;omega,
        fun hit => h.odd _ (by omega) hit (by omega)⟩
    have doubled' : doubled (2*(n/3)-1) := by
      refine ⟨by omega,?_⟩
      rw [show (2*(n/3)-1+1)/2=n/3 by omega]
      exact ((h.triple n (by omega)).mp yes).2
    unfold left at z
    rw [z,h.before_three size yes,h.doubled_two (by omega) doubled']
    exact iff_of_true (by decide) yes
  have z : left (n-1) := (h.left_rule _ (by omega)).mpr
    ⟨fun hit => by have := ((h.triple _ (by omega)).mp hit).1;omega,
      by rwa [Nat.sub_add_cancel (by omega)]⟩
  have q : right (2*(n/3)-1) := (h.right_rule _ (by omega)).mpr (by
    rintro ⟨_,bad⟩
    rw [show (2*(n/3)-1+1)/2=n/3 by omega] at bad
    exact yes ((h.triple _ (by omega)).mpr ⟨dv,bad⟩))
  unfold left at z
  unfold right at q
  rw [show 5*n-6=5*(n-1)-1 by omega,z,q]
  exact iff_of_false (duplicate (.inr rfl)) yes

theorem Law.four (h : Law b) (size : 12000*b ≤ x) :
    value 1 4 x=4 ↔ x%10=8 ∧ event ((x+12)/10) := by
  have := h.pos
  constructor
  · intro high
    have six := six_of_four (by omega) high
    rcases (show x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 by omega) with r|r|r|r|r
    · exact False.elim (h.no_center_four (n := x/30) (by omega) (by rwa [show 30*(x/30)=x by omega]))
    · have z : value 1 4 (5*(x/5)+1)=4 := by rwa [show 5*(x/5)+1=x by omega]
      by_cases e : doubled (x/5)
      · have := h.doubled_two (by omega) e;omega
      have := (h.right_rule _ (by omega)).mpr e
      unfold right at this
      omega
    · have one := h.two (n := x/5) (by omega)
      rw [show 5*(x/5)+2=x by omega] at one
      omega
    · exact ⟨by omega,(h.four_at (by omega) (by omega)).mp (by
        rwa [show 10*((x+12)/10)-12=x by omega])⟩
    have z : left ((x+1)/5) := (h.left_rule _ (by omega)).mpr
      ⟨fun hit => by have := ((h.triple _ (by omega)).mp hit).1;omega,
        fun hit => h.odd _ (by omega) hit (by omega)⟩
    unfold left at z
    rw [show 5*((x+1)/5)-1=x by omega] at z
    omega
  rintro ⟨r,hit⟩
  have dv := ((h.triple _ (by omega)).mp hit).1
  have eq := (h.four_at (by omega) dv).mpr hit
  rwa [show 10*((x+12)/10)-12=x by omega] at eq

theorem Law.four_half (h : Law b) (size : 12000*b ≤ x) :
    value 1 4 x=4 ↔ x%10=8 ∧ value 1 4 (x/2+4)=0 := by
  rw [h.four size]
  apply and_congr_right
  intro e
  unfold event
  rw [show 5*((x+12)/10)-2=x/2+4 by omega]

theorem Law.four_right (h : Law b) (size : 12000*b ≤ x) :
    value 1 4 x=4 ↔ x%10=8 ∧ value 1 4 (x+8)=2 := by
  have := h.pos
  rw [h.four size]
  apply and_congr_right
  intro e
  rw [show x+8=5*(2*((x+12)/10)-1)+1 by omega,h.right_exact (by omega),doubled,
    show (2*((x+12)/10)-1+1)/2=(x+12)/10 by omega]
  exact (and_iff_right (by omega)).symm

theorem Law.four_triple (h : Law b) (size : 12000*b ≤ x) :
    value 1 4 (3*x+24)=4 ↔ value 1 4 x=4 := by
  rw [h.four (x := 3*x+24) (by omega),h.four size]
  by_cases e : x%10=8
  · rw [show (3*x+24+12)/10=3*((x+12)/10) by omega,h.mult (by omega)]
    exact and_congr (by omega) Iff.rfl
  exact iff_of_false (fun q => by omega) (fun q => by omega)

end IMark.Long.Rank.Phase14.Tail
