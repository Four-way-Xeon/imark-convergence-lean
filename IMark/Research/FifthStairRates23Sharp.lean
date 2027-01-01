import IMark.Research.FifthStairRates23Six

/-!
# Sharp signed constants, thresholds and every equality case

All constants refer to the displayed numerator and denominator. The
critical base six has exactly three violations of the eventual lower
bound, and the last one fixes the earliest possible cutoff.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

theorem spec (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) (a : Nat) :
    UpperAt d F a ∧ LowerAt d F a ∧
    (downNum d*a+tailGap d ≤ downDen d*F a ↔ ¬ (d=6 ∧ 145≤a ∧ a≤147)) ∧
    (downNum d*a+tailGap d=downDen d*F a ↔ LateHit d a) := by
  by_cases e : d=6
  · subst d
    obtain ⟨u,l,t,h⟩ := six form a
    refine ⟨u,l,?_,h⟩
    change 5*a+1693 ≤ 19*F a ↔ _
    omega
  obtain ⟨u,l⟩ := large (by omega) form a
  have eq : tailGap d=downGap d := by simp [tailGap,downGap,e]
  have hits : LateHit d a ↔ BottomHit d a := by simp [LateHit,BottomHit,e]
  rw [eq,hits]
  exact ⟨u,l,⟨fun _ bad => e bad.1,fun _ => l.1⟩,l.2⟩

theorem upper (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) :
    Joint.Upper F (upNum d) (upDen d) (upConstant d) := by
  refine ⟨(positive hd).1,fun a => (spec hd hm form a).1.1,?_⟩
  intro N
  obtain ⟨a,le,hit⟩ := top_often hd N
  have e := (spec hd hm form a).1.2.mpr hit
  exact ⟨a,le,by omega⟩

theorem lower (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) :
    Joint.Lower F (downNum d) (downDen d) (tailGap d) := by
  refine ⟨(positive hd).2,fun a => ?_,?_⟩
  · have e := (spec hd hm form a).2.1.1
    omega
  intro N
  obtain ⟨a,le,hit⟩ := late_often hd N
  have e := (spec hd hm form a).2.2.2.mpr hit
  exact ⟨a,le,by omega⟩

structure Sharp (score : Nat → Int) (all late : Int) (first : Nat)
    (peak recurring : Nat → Prop) : Prop where
  cap : ∀ a, score a ≤ all
  reached : ∃ a, peak a
  peaks : ∀ a, score a=all ↔ peak a
  repeats : ∀ N, ∃ a, N ≤ a ∧ recurring a
  equal : ∀ a, score a=late ↔ recurring a
  earliest : ∀ N, (∀ a, N ≤ a → score a ≤ late) ↔ first ≤ N

theorem Sharp.least {score : Nat → Int} {all late : Int} {first : Nat}
    {peak recurring : Nat → Prop} (h : Sharp score all late first peak recurring)
    (z : Int) :
    ((∀ a, score a ≤ z) ↔ all ≤ z) ∧
    ((∃ N, ∀ a, N ≤ a → score a ≤ z) ↔ late ≤ z) := by
  constructor
  · constructor
    · intro cap
      obtain ⟨a,hit⟩ := h.reached
      rw [← (h.peaks a).mpr hit]
      exact cap a
    exact fun le a => Int.le_trans (h.cap a) le
  constructor
  · rintro ⟨N,cap⟩
    obtain ⟨a,le,hit⟩ := h.repeats N
    rw [← (h.equal a).mpr hit]
    exact cap a le
  intro le
  exact ⟨first,fun a lo =>
    Int.le_trans ((h.earliest first).mpr (Nat.le_refl _) a lo) le⟩

theorem upper_sharp (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) :
    Sharp (upScore d F) (upConstant d) (upConstant d) 0 (TopHit d) (TopHit d) := by
  have all (a : Nat) : upScore d F a ≤ upConstant d := by
    have := (spec hd hm form a).1.1
    unfold upScore
    omega
  have eq (a : Nat) : upScore d F a=upConstant d ↔ TopHit d a := by
    rw [← (spec hd hm form a).1.2]
    unfold upScore
    omega
  obtain ⟨a,_,hit⟩ := top_often hd 0
  exact ⟨all,⟨a,hit⟩,eq,top_often hd,eq,fun _ =>
    ⟨fun _ => Nat.zero_le _,fun _ a _ => all a⟩⟩

theorem violations (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) (a : Nat) :
    -(tailGap d:Int) < downScore d F a ↔ d=6 ∧ 145≤a ∧ a≤147 := by
  have := (spec hd hm form a).2.2.1
  unfold downScore
  omega

theorem lower_sharp (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) :
    Sharp (downScore d F) (-(downGap d:Int)) (-(tailGap d:Int))
      (cutoff d) (BottomHit d) (LateHit d) := by
  refine ⟨?_,?_,?_,late_often hd,?_,?_⟩
  · intro a
    have := (spec hd hm form a).2.1.1
    unfold downScore
    omega
  · by_cases e : d=6
    · exact ⟨147,by simp [BottomHit,e]⟩
    obtain ⟨a,_,hit⟩ := late_often hd 0
    exact ⟨a,by simpa [BottomHit,LateHit,e] using hit⟩
  · intro a
    rw [← (spec hd hm form a).2.1.2]
    unfold downScore
    omega
  · intro a
    rw [← (spec hd hm form a).2.2.2]
    unfold downScore
    omega
  intro N
  unfold cutoff
  constructor
  · intro cap
    split
    · rename_i e
      by_cases le : N ≤ 147
      · have bad := (violations hd hm form 147).mpr ⟨e,by decide,by decide⟩
        have := cap 147 le
        omega
      omega
    exact Nat.zero_le _
  intro start a le
  have test := violations hd hm form a
  split at start <;> omega

end IMark.Driven.Fifth.Stair.Second
