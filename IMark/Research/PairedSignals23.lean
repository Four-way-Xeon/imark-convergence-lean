import IMark.Research.PairedDefs23
import IMark.Research.Waves23

/-!
# Local signals in the half-scale input for subtractions 2 and 3

Here y denotes the centre at half scale. The left and right events
and their delayed copies obey exact rules locally in a zone of high
weights. All statements apply to finite zones, without an eventual
condition on the game.
-/

namespace IMark.Long.Paired23.Signals

open Tracks Waves23 OffsetGrid

variable {x y z : Nat}

def C (y : Nat) := 2 ∣ y ∧ R (y/2)
def D (y : Nat) := L (y+5)
def F (y : Nat) := R (y+10)
def G (y : Nat) := 2 ∣ y ∧ F (y/2)

private theorem center (h : Zone y 2) : value 2 3 y ≠ 0 :=
  weight_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (h.high y (by omega) (by omega) rfl))

private theorem apart (hy : 1 ≤ y) (hl : L y) (hr : R y) : False := by
  apply add_u_ne (by decide : 0 < 2) (show value 2 3 (y-1) = 0 from hl)
  rw [show y-1+2 = y+1 by omega]
  exact hr

private theorem no_left (h : Zone y 60) (he : 2 ∣ y) (hl : L (y/2)) : ¬ L y := by
  have hy := h.left
  have h₂ : value 2 3 (y-2) ≠ 0 := by
    intro hz
    apply quotient_ne (.inl rfl) (by omega) _ hl
    rwa [show 2*(y/2-1) = y-2 by omega]
  have hp : Zone (y-5) 2 := h.sub (by omega) (by omega) (by omega)
  have h₃ := hp.pair.resolve_right (by rwa [show y-5+3 = y-2 by omega])
  intro hz
  apply sub_u_ne (by decide) (by omega) hz
  rwa [show y-1-2 = y-5+2 by omega]

/-- Exact form of the right event, including the converse of originR. -/
theorem right (h : Zone y 200) : R y ↔ 2 ∣ y ∧ L (y/2) := by
  have hy := h.left
  refine ⟨originR (h.trim (by decide)), ?_⟩
  rintro ⟨he,hl⟩
  have ht : Zone (y/2) 60 := h.half (by omega) (by decide)
  have hg : ¬ 3 ∣ y+1 := by
    rcases originL ht hl with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ y+1)).mpr
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply quotient_ne (.inl rfl) (by omega) _ hl
    rwa [show 2*(y/2-1) = y+1-3 by omega]
  · rw [show y+1-2 = y-1 by omega]
    exact no_left (h.trim (by decide)) he hl
  · intro gate
    have := gate_dvd gate
    omega

theorem left_third (h : Zone y 6000) (hd : 9 ∣ y) : L y ↔ L (y/3) := by
  have hy := h.left
  constructor
  · intro he
    rcases originL (h.trim (by decide)) he with ⟨_,hl⟩|⟨_,_,_⟩
    · exact hl
    omega
  intro he
  have ht : Zone (y/3) 1800 := h.third (by omega) (by decide)
  have hy₂ : 2 ∣ y := by
    by_cases ho : 2 ∣ y
    · exact ho
    exact False.elim (odd_excluded ht he (by omega) (by omega))
  apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ y-1)).mpr
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hr : R (y-5) := by unfold R; rwa [show y-5+1 = y-1-3 by omega]
    have := (originR (h.sub (by omega) (by omega) (by omega)) hr).1
    omega
  · intro hz
    apply quotient_ne (.inr rfl) (by omega) _ he
    rwa [show 3*(y/3-1) = y-1-2 by omega]
  · intro gate
    have := gate_dvd gate
    omega

theorem right_third (h : Zone y 12000) (hd : 9 ∣ y) : R y ↔ R (y/3) := by
  have ht : Zone (y/3) 200 := h.third (by omega) (by decide)
  rw [right (h.trim (by decide)), right ht]
  by_cases he : 2 ∣ y
  · have hh : Zone (y/2) 6000 := h.half (by omega) (by decide)
    rw [left_third hh (by omega),show y/2/3 = y/3/2 by omega]
    simp [he,show 2 ∣ y/3 by omega]
  simp [he,show ¬2 ∣ y/3 by omega]

/-- An extra left event five heaps later requires a right event at
the exact quarter of the original centre. -/
theorem delayed (h : Zone y 3000) (hd : 3 ∣ y) : D y ↔ L y ∧ 4 ∣ y ∧ R (y/4) := by
  have hy := h.left
  have hleft : D y → L y := by
    intro he
    rcases originL (x := y+5) (h.sub (by omega) (by omega) (by omega)) he with
      ⟨_,_⟩|⟨hl,_,_⟩
    · omega
    simpa using hl
  by_cases hl : L y
  · have he : 2 ∣ y := by
      by_cases h₂ : 2 ∣ y
      · exact h₂
      exact False.elim (odd_excluded (h.trim (by decide)) hl h₂ hd)
    have hh : Zone (y/2) 2 := h.half (by omega) (by decide)
    have hn : ¬ L (y/2) := fun hz => no_left (h.trim (by decide)) he hz hl
    have hg : D y ↔ value 2 3 (y/2+2) ≠ 0 := by
      change value 2 3 (y+5-1) = 0 ↔ _
      rw [show y+5-1 = y-1+(2+3) by omega]
      constructor
      · intro hz
        apply quotient_ne (.inl rfl) (by omega)
        rwa [show 2*(y/2+2) = y-1+(2+3) by omega]
      · intro hb
        apply (real_step (by decide) (by decide) hl).2.2.mpr
        intro gate
        rcases gate_cases gate with ⟨_,hz⟩|⟨_,_⟩
        · apply hb
          rwa [show y/2+2 = (y-1+(2+3))/2 by omega]
        omega
    rw [hg,and_iff_right hl]
    constructor
    · intro hb
      have hg' := gate_of_ne (by decide) (by decide) (by omega) hb
        (by rw [show y/2+2-3 = y/2-1 by omega]; exact hn)
        (by rw [Nat.add_sub_cancel]; exact center hh)
      rcases gate_cases hg' with ⟨_,hz⟩|⟨_,_⟩
      · exact ⟨by omega, by unfold R; rwa [show y/4+1 = (y/2+2)/2 by omega]⟩
      omega
    · rintro ⟨h₄,hr⟩ hz
      apply quotient_ne (.inl rfl) (by omega) _ hr
      rwa [show 2*(y/4+1) = y/2+2 by omega]
  exact iff_of_false (mt hleft hl) (fun e => hl e.1)

theorem late_right (h : Zone y 300) : F y ↔ 2 ∣ y ∧ D (y/2) := by
  have := h.left
  unfold F D
  rw [right (h.sub (by omega) (by omega) (by omega)),show (y+10)/2 = y/2+5 by omega]
  exact and_congr (by omega) Iff.rfl

theorem delayed_third (h : Zone y 48000) (hd : 9 ∣ y) : D y ↔ D (y/3) := by
  have ht : Zone (y/3) 3000 := h.third (by omega) (by decide)
  rw [delayed (h.trim (by decide)) (by omega),delayed ht (by omega),
    left_third (h.trim (by decide)) hd]
  by_cases he : 4 ∣ y
  · have hh : Zone (y/2) 24000 := h.half (by omega) (by decide)
    have hq : Zone (y/4) 12000 := hh.half (by omega) (by decide)
    rw [right_third hq (by omega),show y/4/3 = y/3/4 by omega]
    simp [he,show 4 ∣ y/3 by omega]
  simp [he,show ¬ 4 ∣ y/3 by omega]

theorem F_third (h : Zone y 96000) (hd : 9 ∣ y) : F y ↔ F (y/3) := by
  have ht : Zone (y/3) 300 := h.third (by omega) (by decide)
  rw [late_right (h.trim (by decide)), late_right ht]
  by_cases he : 2 ∣ y
  · have hh : Zone (y/2) 48000 := h.half (by omega) (by decide)
    rw [delayed_third hh (by omega),show y/2/3 = y/3/2 by omega]
    simp [he,show 2 ∣ y/3 by omega]
  simp [he,show ¬2 ∣ y/3 by omega]

theorem C_third (h : Zone y 24000) (hd : 9 ∣ y) : C y ↔ C (y/3) := by
  unfold C
  by_cases he : 2 ∣ y
  · have hh : Zone (y/2) 12000 := h.half (by omega) (by decide)
    rw [right_third hh (by omega),show y/2/3 = y/3/2 by omega]
    simp [he,show 2 ∣ y/3 by omega]
  simp [he,show ¬2 ∣ y/3 by omega]

theorem G_third (h : Zone y 192000) (hd : 9 ∣ y) : G y ↔ G (y/3) := by
  unfold G
  by_cases he : 2 ∣ y
  · have hh : Zone (y/2) 96000 := h.half (by omega) (by decide)
    rw [F_third hh (by omega),show y/2/3 = y/3/2 by omega]
    simp [he,show 2 ∣ y/3 by omega]
  simp [he,show ¬2 ∣ y/3 by omega]

/-- The six contributions to the symmetric difference, using the stored
indices at twice the physical scale of y. Contributions may coincide. -/
def Diff (y i : Nat) : Prop :=
  (L y ∧ (i=114 ∨ i=118 ∨ i=124)) ∨
  (R y ∧ (i=116 ∨ i=122 ∨ i=126)) ∨
  (C y ∧ i=124) ∨
  (D y ∧ (i=128 ∨ i=134 ∨ i=144)) ∨
  (F y ∧ (i=136 ∨ i=142 ∨ i=146 ∨ i=186)) ∨
  (G y ∧ i=164)

theorem diff_third (h : Zone y 192000) (hd : 9 ∣ y) (i : Nat) :
    Diff y i ↔ Diff (y/3) i := by
  unfold Diff
  rw [left_third (h.trim (by decide)) hd, right_third (h.trim (by decide)) hd,
    C_third (h.trim (by decide)) hd,delayed_third (h.trim (by decide)) hd,
    F_third (h.trim (by decide)) hd,G_third h hd]

/-- Adjacent scales cannot both carry left events. An extra left
event at y+5 also excludes a right event at y/2. These restrictions
leave exactly the eight listed candidate profiles. -/
theorem table (h : Zone y 192000) (hd : 9 ∣ y) :
    ∃ p, p < 8 ∧ ∀ i, Diff y i ↔ i ∈ deviations p := by
  have hy := h.left
  have dA : D y → L y := fun e => ((delayed (h.trim (by decide)) (by omega)).mp e).1
  have fB : F y → R y := by
    intro e
    obtain ⟨he,hh⟩ := (late_right (h.trim (by decide))).mp e
    have ht : Zone (y/2) 3000 := h.half (by omega) (by decide)
    exact (right (h.trim (by decide))).mpr ⟨he,((delayed ht (by omega)).mp hh).1⟩
  have gC : G y → C y := by
    rintro ⟨he,hf⟩
    have ht : Zone (y/2) 6000 := h.half (by omega) (by decide)
    obtain ⟨he',hh⟩ := (late_right (ht.trim (by decide))).mp hf
    have hq : Zone (y/2/2) 3000 := ht.half (by omega) (by decide)
    have ha := ((delayed hq (by omega)).mp hh).1
    exact ⟨he,(right (ht.trim (by decide))).mpr ⟨he',ha⟩⟩
  have dC : D y → ¬ C y := by
    rintro hD ⟨he,hc⟩
    obtain ⟨_,_,hr⟩ := (delayed (h.trim (by decide)) (by omega)).mp hD
    have ht : Zone (y/2) 200 := h.half (by omega) (by decide)
    have hl := ((right ht).mp hc).2
    rw [show y/2/2 = y/4 by omega] at hl
    exact apart (by omega) hl hr
  by_cases hB : R y
  · have hA : ¬ L y := fun e => apart (by omega) e hB
    have hC : ¬ C y := fun e => apart (by omega)
      ((right (h.trim (by decide))).mp hB).2 e.2
    have hD := mt dA hA
    have hG := mt gC hC
    by_cases hF : F y
    · exact ⟨5,by decide,fun i => by simp [Diff,deviations,hA,hB,hC,hD,hF,hG,or_assoc]⟩
    · exact ⟨2,by decide,fun i => by simp [Diff,deviations,hA,hB,hC,hD,hF,hG]⟩
  have hF := mt fB hB
  by_cases hA : L y
  · by_cases hD : D y
    · have hC := dC hD
      have hG := mt gC hC
      exact ⟨4,by decide,fun i => by simp [Diff,deviations,hA,hB,hC,hD,hF,hG,or_assoc]⟩
    by_cases hG : G y
    · exact ⟨7,by decide,fun i => by simp [Diff,deviations,hA,hB,hD,hF,hG];grind⟩
    · exact ⟨1,by decide,fun i => by simp [Diff,deviations,hA,hB,hD,hF,hG];grind⟩
  have hD := mt dA hA
  by_cases hC : C y
  · by_cases hG : G y
    · exact ⟨6,by decide,fun i => by simp [Diff,deviations,hA,hB,hC,hD,hF,hG]⟩
    · exact ⟨3,by decide,fun i => by simp [Diff,deviations,hA,hB,hC,hD,hF,hG]⟩
  have hG := mt gC hC
  exact ⟨0,by decide,fun i => by simp [Diff,deviations,hA,hB,hC,hD,hF,hG]⟩

end IMark.Long.Paired23.Signals
