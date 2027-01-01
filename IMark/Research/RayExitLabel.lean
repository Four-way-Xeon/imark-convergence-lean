import IMark.Research.RayExitBase

/-!
# Canonical extension of an odd ray to its primitive index

A label records the eventual truth of G(5·3^j·n−2)=0. It is
defined without a choice of cutoff. Once no intrinsic exception
follows P, an odd index n can be read directly whenever 15n−10>P.
-/

namespace IMark.Long.Rank.Phase14.Exit

open Tail IMark.Long.Tracks

variable {P n : Nat}

/-- The primitive label, extended to every point on its ternary ray. -/
def Label (n : Nat) := ¬ 2 ∣ n ∧ ∃ a, ∀ j, a ≤ j → event (3^j*n)

theorem label_step : Label (3*n) ↔ Label n := by
  constructor
  · rintro ⟨odd,a,all⟩
    refine ⟨by omega,a+1,?_⟩
    rintro (_|j) hj
    · omega
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact all _ (by omega)
  rintro ⟨odd,a,all⟩
  refine ⟨by omega,a,?_⟩
  intro j hj
  rw [←Nat.mul_assoc,←Nat.pow_succ]
  exact all _ (by omega)

/-- The odd event at 3n reads its predecessor through the quotient
of 15n−6. All other possible sources are intrinsic exceptions. -/
theorem Clear.read (h : Clear P) (odd : ¬ 2 ∣ n) (lo : P < 15*n-10) :
    event (3*n) ↔ event n := by
  unfold event
  constructor
  · intro e
    have ne : ¬Z (15*n-6) := by
      rw [show 15*n-6=5*(3*n)-2-4 by omega]
      exact sub_v_ne (by decide) (by omega) e
    have g := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (m := 15*n-6)
      (by omega) ne (h.off (by omega) (by omega)) (h.off (by omega) (by omega))
    rcases gate_cases g with ⟨d,_⟩|⟨_,z⟩
    · omega
    rwa [show (15*n-6)/3=5*n-2 by omega] at z
  intro e
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,h.off (by omega) (by omega),?_⟩
  · rw [show 5*(3*n)-2-4=3*(5*n-2) by omega]
    exact fun z => quotient_ne (Or.inr rfl) (by omega) z e
  intro g
  have := gate_dvd g
  omega

theorem Clear.label (h : Clear P) (lo : P < 15*n-10) :
    Label n ↔ ¬ 2 ∣ n ∧ event n := by
  have all (j : Nat) (odd : ¬ 2 ∣ n) : event (3^j*n) ↔ event n := by
    induction j generalizing n with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ,Nat.mul_assoc,ih (n := 3*n) (by omega) (by omega),h.read odd lo]
  constructor
  · rintro ⟨odd,a,q⟩
    exact ⟨odd,(all a odd).mp (q a (Nat.le_refl _))⟩
  rintro ⟨odd,e⟩
  exact ⟨odd,0,fun j _ => (all j odd).mpr e⟩

theorem Clear.event_label (h : Clear P) (lo : P < 5*n-2) : Label n ↔ event n := by
  rw [h.label (by omega)]
  exact ⟨And.right,fun e => ⟨h.odd lo e,e⟩⟩

/-- A large primitive index has no possible source. -/
theorem Clear.dvd (h : Clear P) (lo : P < 5*n-10) (l : Label n) : 3 ∣ n := by
  obtain ⟨odd,e⟩ := (h.label (by omega : P < 15*n-10)).mp l
  apply Classical.byContradiction
  intro no
  have hit : Z (5*n-6) := by
    apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
    refine ⟨h.off (by omega) (by omega),h.off (by omega) (by omega),?_⟩
    intro g
    have := gate_dvd g
    omega
  unfold event at e
  apply sub_v_ne (by decide : 0 < 4) (by omega) e
  rwa [show 5*n-2-4=5*n-6 by omega]

def Primitive (r : Nat) : Prop := Label r ∧ ¬3 ∣ r

theorem Clear.catalog (h : Clear P) :
    SparseWaves.RayCode14.Catalog Primitive ((P+10)/5) where
  bound r e := by
    apply Nat.le_of_not_gt
    intro gt
    exact e.2 (h.dvd (by omega : P < 5*r-10) e.1)
  odd _ e := e.1.1
  primitive _ e := e.2

end IMark.Long.Rank.Phase14.Exit
