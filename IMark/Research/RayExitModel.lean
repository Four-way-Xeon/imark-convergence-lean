import IMark.Research.RayExitLabel

/-!
# Comparing actual losses with the primitive extension

The four-offset formula is exactly Four.hit. Here the centres start at
5*r for each primitive label r, so the comparison is defined even
before the 45*r markers of the eventual catalogue.
-/

namespace IMark.Long.Rank.Phase14.Exit

open Tail SparseWaves IMark.Long.Tracks

variable {P n x y : Nat}

def Centre (x : Nat) := 5 ∣ x ∧ Label (x/5)

def Ideal (x : Nat) := Four.hit Centre x

theorem centre_odd (h : Centre x) : ¬2 ∣ x := by
  have := h.1
  have := h.2.1
  omega

theorem centre_step : Centre (3*x) ↔ Centre x := by
  unfold Centre
  by_cases d : 5 ∣ x
  · rw [and_iff_right d,and_iff_right (by omega : 5 ∣ 3*x),
      show 3*x/5=3*(x/5) by omega,label_step]
  simp [d,show ¬5 ∣ 3*x by omega]

theorem Clear.centre_dvd (h : Clear P) (lo : P < x-10) (c : Centre x) : 3 ∣ x := by
  have := c.1
  have := h.dvd (by omega : P < 5*(x/5)-10) c.2
  omega

theorem Clear.centre (h : Clear P) (d : 5 ∣ x) (lo : P < x-2) :
    Centre x ↔ Z (x-2) := by
  rw [Centre,and_iff_right d,h.event_label (by omega),event,show 5*(x/5)=x by omega]

theorem Clear.mark (h : Clear P) (lo : P < 3*x-10) (c : Centre x) : Z (x-2) := by
  have d := c.1
  have e := ((h.label (by omega : P < 15*(x/5)-10)).mp c.2).2
  unfold event at e
  rwa [show 5*(x/5)=x by omega] at e

theorem bad_excludes {x : Nat} (b : Bad x) : ¬ Ideal x := by
  have r := b.2
  rintro (⟨i,_⟩|⟨i,c⟩|⟨i,_⟩)
  · omega
  · exact centre_odd c (by omega)
  omega

private theorem update (lo : 4 ≤ x) : Z x ↔ Free 1 4 Z x :=
  RayCode14.updated lo (value_eq _ _ _)

/-- No extra losses lie past P. The half-heap in the right flank
can already be read via its triple, even when it is at most P. -/
theorem Clear.included (h : Clear P) (size : 10 ≤ P) (lo : P < x) (z : Z x) :
    Ideal x := by
  have r : x%5=1 ∨ x%5=3 ∨ x%5=4 := by
    have n : ¬ (x%5=0 ∨ x%5=2 ∨ x%10=8) := fun r => h.off lo r z
    omega
  rcases r with r|r|r
  · refine .inl ⟨r,?_⟩
    rintro ⟨d,c⟩
    apply ((update (by omega)).mp z).2.2.1 (by omega)
    rw [show x/2=(x+4)/2-2 by omega]
    exact h.mark (by omega) c
  · refine .inr (.inl ⟨r,(h.centre (by omega) (by omega : P < x+2-2)).mpr ?_⟩)
    simpa only [Nat.add_sub_cancel] using z
  refine .inr (.inr ⟨r,?_,?_⟩)
  · intro c
    apply sub_u_ne (by decide : 0 < 1) (by omega) z
    rw [show x-1=x+1-2 by omega]
    exact h.mark (by omega) c
  intro c
  apply add_v_ne (by decide : 0 < 4) z
  rw [show x+4=x+6-2 by omega]
  exact h.mark (by omega) c

/-- Beyond the subtraction fringe, an ideal loss is missing precisely
when an available quotient is itself an intrinsic exception. -/
theorem Clear.missing (h : Clear P) (lo : P+4 < x) (id : Ideal x) :
    ¬ Z x ↔ (2 ∣ x ∧ Bad (x/2)) ∨ (3 ∣ x ∧ Bad (x/3)) := by
  constructor
  · intro nz
    rcases id with ⟨r,no⟩|⟨r,c⟩|⟨r,a,b⟩
    · have g := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (m := x)
        (by omega) nz (h.off (by omega) (by omega)) (h.off (by omega) (by omega))
      rcases gate_cases g with ⟨d,z⟩|⟨d,z⟩
      · refine .inl ⟨d,z,?_⟩
        by_cases even : 2 ∣ (x+4)/2
        · omega
        exfalso
        apply no
        refine ⟨by omega,by omega,(h.label (by omega)).mpr ⟨by omega,?_⟩⟩
        unfold event
        rwa [show 5*((x+4)/2/5)-2=x/2 by omega]
      exact .inr ⟨d,z,by omega⟩
    · exfalso
      apply nz
      rw [show x=x+2-2 by omega]
      exact h.mark (by omega) c
    have first : ¬ Z (x-1) := by
      intro z
      apply a
      apply (h.centre (by omega) (by omega : P < x+1-2)).mpr
      rwa [show x+1-2=x-1 by omega]
    have g := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (m := x)
      (by omega) nz (h.off (by omega) (by omega)) first
    rcases gate_cases g with ⟨d,z⟩|⟨d,z⟩
    · exact .inl ⟨d,z,by omega⟩
    refine .inr ⟨d,z,?_⟩
    by_cases even : 2 ∣ x/3+2
    · omega
    exfalso
    apply b
    rw [show x+6=3*(x/3+2) by omega,centre_step]
    refine ⟨by omega,(h.label (by omega)).mpr ⟨by omega,?_⟩⟩
    unfold event
    rwa [show 5*((x/3+2)/5)-2=x/3 by omega]
  intro hit z
  have f := (update (by omega)).mp z
  rcases hit with ⟨d,b⟩|⟨d,b⟩
  · exact f.2.2.1 d b.1
  exact f.2.2.2 d b.1

theorem Clear.exact (h : Clear P) (size : 10 ≤ P) (lo : 3*P < x) :
    Z x ↔ Ideal x := by
  refine ⟨h.included size (by omega),?_⟩
  intro id
  apply Classical.byContradiction
  intro miss
  rcases (h.missing (by omega) id).mp miss with ⟨d,b⟩|⟨d,b⟩
  · exact h _ (by omega) b
  exact h _ (by omega) b

end IMark.Long.Rank.Phase14.Exit
