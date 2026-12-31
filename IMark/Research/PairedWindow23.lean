import IMark.Research.PairedSignals23

/-!
# Projecting the six signals onto a finite window

The centre y is a multiple of 135. Another multiple of 135 cannot
occur in the short window around it. The local source theorems for
left and right events thus identify all possible division inputs,
including those at one half and one third of the window.
-/

namespace IMark.Long.Paired23.Signals

open Tracks Waves23 OffsetGrid

variable {x y z i : Nat}

private structure Near (y x : Nat) : Prop where
  low : y ≤ x+65
  high : x ≤ y+65
  five : 5 ∣ x

private theorem nearby (hy : 135 ∣ y) (hx : Near y x) (hz : z ≤ 30) (hd : 5 ∣ z)
    (hq : 27 ∣ x-z) (hl : z ≤ x) : x = y+z := by
  have hf : 5 ∣ x-z := Nat.dvd_sub hx.five hd
  have he : 135 ∣ x-z := (by decide : Nat.Coprime 5 27).mul_dvd_of_dvd_of_dvd hf hq
  have := hx.low
  have := hx.high
  omega

private theorem large (h : Zone y 1000000) (hx : Near y x) : 100 ≤ x := by
  have := h.left
  have := hx.low
  omega

private theorem around (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    Zone x 500000 := by
  have := hx.low
  have := hx.high
  have := hx.five
  exact h.sub (by omega) (by omega) (by omega)

private theorem at_left (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    L x ↔ (x=y ∧ L y) ∨ (x=y+5 ∧ D y) := by
  constructor
  · intro he
    have := large h hx
    have hr : Zone x (2100*3^3) := (around h hy hx).trim (by decide)
    rcases left_residues hr he with hd|hd
    · exact Or.inl ⟨nearby hy hx (by decide : 0 ≤ 30) (by decide) hd (by omega),
        by rwa [show y = x from (nearby hy hx (by decide : 0 ≤ 30) (by decide) hd (by omega)).symm]⟩
    · have eq := nearby hy hx (by decide : 5 ≤ 30) (by decide) hd (by omega)
      exact Or.inr ⟨eq,by unfold D; rwa [← eq]⟩
  rintro (⟨rfl,he⟩|⟨rfl,he⟩) <;> exact he

private theorem at_right (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    R x ↔ (x=y ∧ R y) ∨ (x=y+10 ∧ F y) := by
  constructor
  · intro he
    have := large h hx
    have hr : Zone x (4200*3^3) := (around h hy hx).trim (by decide)
    rcases right_residues hr he with hd|hd
    · have eq : x=y := nearby hy hx (by decide : 0 ≤ 30) (by decide) hd (by omega)
      exact Or.inl ⟨eq,by rwa [← eq]⟩
    · have eq := nearby hy hx (by decide : 10 ≤ 30) (by decide) hd (by omega)
      exact Or.inr ⟨eq,by unfold F; rwa [← eq]⟩
  rintro (⟨rfl,he⟩|⟨rfl,he⟩) <;> exact he

private theorem half_right (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    2 ∣ x ∧ R (x/2) ↔ (x=y ∧ C y) ∨ (x=y+20 ∧ G y) := by
  constructor
  · rintro ⟨he,hr⟩
    have := large h hx
    have hh : Zone (x/2) (4200*3^3) := (around h hy hx).half (by omega) (by decide)
    rcases right_residues hh hr with hd|hd
    · have eq : x=y := nearby hy hx (by decide : 0 ≤ 30) (by decide) (by omega) (by omega)
      exact Or.inl ⟨eq,by rw [← eq];exact ⟨he,hr⟩⟩
    · have eq := nearby hy hx (by decide : 20 ≤ 30) (by decide) (by omega) (by omega)
      exact Or.inr ⟨eq,by omega,by unfold F; rwa [show y/2+10 = x/2 by omega]⟩
  rintro (⟨rfl,he⟩|⟨he,hd,hr⟩)
  · exact he
  exact ⟨by omega,by rw [show x/2 = y/2+10 by omega];exact hr⟩

private theorem third_left (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    3 ∣ x ∧ L (x/3) ↔ (x=y ∧ L y) ∨ (x=y+15 ∧ D y) := by
  have ha := left_third (h.trim (by decide)) (by omega)
  have hb := delayed_third (h.trim (by decide)) (by omega)
  constructor
  · rintro ⟨he,hl⟩
    have := large h hx
    have ht : Zone (x/3) (2100*3^3) := (around h hy hx).third (by omega) (by decide)
    rcases left_residues ht hl with hd|hd
    · have eq : x=y := nearby hy hx (by decide : 0 ≤ 30) (by decide) (by omega) (by omega)
      exact Or.inl ⟨eq,ha.mpr (by rwa [← eq])⟩
    · have eq := nearby hy hx (by decide : 15 ≤ 30) (by decide) (by omega) (by omega)
      exact Or.inr ⟨eq,hb.mpr (by unfold D; rwa [show y/3+5 = x/3 by omega])⟩
  rintro (⟨he,hl⟩|⟨he,hl⟩)
  · exact ⟨by omega,by rw [he];exact ha.mp hl⟩
  exact ⟨by omega,by rw [show x/3 = y/3+5 by omega];exact hb.mp hl⟩

private theorem third_right (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    3 ∣ x ∧ R (x/3) ↔ (x=y ∧ R y) ∨ (x=y+30 ∧ F y) := by
  have ha := right_third (h.trim (by decide)) (by omega)
  have hb := F_third (h.trim (by decide)) (by omega)
  constructor
  · rintro ⟨he,hl⟩
    have := large h hx
    have ht : Zone (x/3) (4200*3^3) := (around h hy hx).third (by omega) (by decide)
    rcases right_residues ht hl with hd|hd
    · have eq : x=y := nearby hy hx (by decide : 0 ≤ 30) (by decide) (by omega) (by omega)
      exact Or.inl ⟨eq,ha.mpr (by rwa [← eq])⟩
    · have eq := nearby hy hx (by decide : 30 ≤ 30) (by decide) (by omega) (by omega)
      exact Or.inr ⟨eq,hb.mpr (by unfold F; rwa [show y/3+10 = x/3 by omega])⟩
  rintro (⟨he,hl⟩|⟨he,hl⟩)
  · exact ⟨by omega,by rw [he];exact ha.mp hl⟩
  exact ⟨by omega,by rw [show x/3 = y/3+10 by omega];exact hb.mp hl⟩

private theorem nonzero (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    value 2 3 x ≠ 0 :=
  weight_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 500000)
    ((around h hy hx).high _ (by omega) (by omega) rfl))

private theorem two (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x) :
    value 2 3 (x+2) = 0 ↔ ¬ L x ∧ ¬ (2 ∣ x ∧ R (x/2)) ∧ ¬ (3 ∣ x+5 ∧ L ((x+5)/3)) := by
  have := large h hx
  rw [real_zero_iff (by decide) (by decide) (by omega),
    show x+2-3 = x-1 by omega,Nat.add_sub_cancel,and_iff_right (nonzero h hy hx)]
  refine and_congr Iff.rfl ?_
  rw [← not_or]
  apply not_congr
  constructor
  · intro hg
    rcases gate_cases hg with ⟨hd,hz⟩|⟨hd,hz⟩
    · exact Or.inl ⟨by omega,by unfold R; rwa [show x/2+1 = (x+2)/2 by omega]⟩
    · right
      refine ⟨by omega,?_⟩
      unfold L Grid.leftBit
      rwa [show (x+5)/3-1 = (x+2)/3 by omega]
  · rintro (⟨he,hr⟩|⟨he,hl⟩)
    · apply List.mem_map.mpr
      exact ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,by omega,rfl⟩,
        by rw [show (x+2)/2 = x/2+1 by omega];exact hr⟩
    · apply List.mem_map.mpr
      exact ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,by omega,rfl⟩,
        by rw [show (x+2)/3 = (x+5)/3-1 by omega];exact hl⟩

private theorem three (h : Zone y 1000000) (hy : 135 ∣ y) (hx : Near y x)
    (hx' : Near y (x+5)) :
    value 2 3 (x+3) = 0 ↔ ¬ R x ∧ ¬ R (x+5) ∧ ¬ (3 ∣ x ∧ R (x/3)) := by
  have := large h hx
  rw [real_zero_iff (by decide) (by decide) (by omega),Nat.add_sub_cancel,
    and_iff_right (nonzero h hy hx),show x+3-2 = x+1 by omega,
    right ((around h hy hx').trim (by decide))]
  refine and_congr Iff.rfl ?_
  rw [← not_or]
  apply not_congr
  constructor
  · intro hg
    rcases gate_cases hg with ⟨hd,hz⟩|⟨hd,hz⟩
    · left
      refine ⟨by omega,?_⟩
      unfold L Grid.leftBit
      rwa [show (x+5)/2-1 = (x+3)/2 by omega]
    · exact Or.inr ⟨by omega,by unfold R; rwa [show x/3+1 = (x+3)/3 by omega]⟩
  · rintro (⟨he,hl⟩|⟨he,hr⟩)
    · apply List.mem_map.mpr
      exact ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,by omega,rfl⟩,
        by rw [show (x+3)/2 = (x+5)/2-1 by omega];exact hl⟩
    · apply List.mem_map.mpr
      exact ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,by omega,rfl⟩,
        by rw [show (x+3)/3 = x/3+1 by omega];exact hr⟩

private theorem local_band (h : Zone y 1000000) (hy : 135 ∣ y)
    (hl : 20 ≤ i) (hu : i ≤ 220) (hh : 5 ∣ x)
    (hx : y+i/2-60 ≤ x+5 ∧ x ≤ y+i/2-60+5) : Near y x := by
  have := h.left
  exact ⟨by omega,by omega,hh⟩

set_option maxHeartbeats 1600000 in
/-- The complete zero indicator in the 101 inspected positions.
Indices i are at the original scale and are even. -/
theorem readout (h : Zone y 1000000) (hy : 135 ∣ y)
    (hl : 20 ≤ i) (hu : i ≤ 220) (he : 2 ∣ i) :
    value 2 3 (y+i/2-60) = 0 ↔ ((i/2%5 = 2 ∨ i/2%5 = 3) ↔ ¬ Diff y i) := by
  let z := y+i/2-60
  have := h.left
  have zdef : z = y+i/2-60 := rfl
  change value 2 3 z = 0 ↔ _
  have cases : i/2%5=0 ∨ i/2%5=1 ∨ i/2%5=2 ∨ i/2%5=3 ∨ i/2%5=4 := by omega
  rcases cases with h₀|h₁|h₂|h₃|h₄
  · have hx := local_band h hy hl hu (x := z) (by omega) (by omega)
    have hd : ¬ Diff y i := by unfold Diff; omega
    exact iff_of_false (nonzero h hy hx) (fun g => by have := g.mpr hd; omega)
  · have hx := local_band h hy hl hu (x := z-1) (by omega) (by omega)
    have hr : value 2 3 z = 0 ↔ R (z-1) := by
      unfold R
      rw [show z-1+1=z by omega]
    rw [hr,at_right h hy hx,show (z-1=y) = (i=122) by apply propext;omega,
      show (z-1=y+10) = (i=142) by apply propext;omega]
    have hc : i%10 = 2 := by omega
    unfold Diff
    grind
  · have hx := local_band h hy hl hu (x := z-2) (by omega) (by omega)
    have hx' := local_band h hy hl hu (x := z-2+5) (by omega) (by omega)
    have hz : value 2 3 z = 0 ↔ value 2 3 (z-2+2) = 0 := by
      rw [show z-2+2=z by omega]
    rw [hz,two h hy hx,at_left h hy hx,half_right h hy hx,third_left h hy hx',
      show (z-2=y) = (i=124) by apply propext;omega,
      show (z-2=y+5) = (i=134) by apply propext;omega,
      show (z-2=y+20) = (i=164) by apply propext;omega,
      show (z-2+5=y) = (i=114) by apply propext;omega,
      show (z-2+5=y+15) = (i=144) by apply propext;omega]
    have hc : i%10 = 4 := by omega
    unfold Diff
    grind
  · have hx := local_band h hy hl hu (x := z-3) (by omega) (by omega)
    have hx' := local_band h hy hl hu (x := z-3+5) (by omega) (by omega)
    have hz : value 2 3 z = 0 ↔ value 2 3 (z-3+3) = 0 := by
      rw [show z-3+3=z by omega]
    rw [hz,three h hy hx hx',at_right h hy hx,at_right h hy hx',third_right h hy hx,
      show (z-3=y) = (i=126) by apply propext;omega,
      show (z-3=y+10) = (i=146) by apply propext;omega,
      show (z-3+5=y) = (i=116) by apply propext;omega,
      show (z-3+5=y+10) = (i=136) by apply propext;omega,
      show (z-3=y+30) = (i=186) by apply propext;omega]
    have hc : i%10 = 6 := by omega
    unfold Diff
    grind
  · have hx := local_band h hy hl hu (x := z+1) (by omega) (by omega)
    have hw : value 2 3 z = 0 ↔ L (z+1) := by unfold L Grid.leftBit;simp
    rw [hw,at_left h hy hx,show (z+1=y) = (i=118) by apply propext;omega,
      show (z+1=y+5) = (i=128) by apply propext;omega]
    have hc : i%10 = 8 := by omega
    unfold Diff
    grind

end IMark.Long.Paired23.Signals
