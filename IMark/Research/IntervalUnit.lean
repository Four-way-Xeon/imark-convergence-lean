import IMark.Research.IntervalClass

/-!
# A single subtraction of one

Two predictions must agree at and after the heap immediately
following a division to a zero. Such heaps have gaps at most 3d.
-/

namespace IMark.Driven.IntervalSteps

structure UnitStep (R : Rules) (d : Nat) : Prop extends Interval R 2 where
  singleton : R.D = [d]

namespace UnitStep

variable {R : Rules} {d q n m a k : Nat} {f g : Nat → Nat}

theorem divisor (c : UnitStep R d) : 1<d := R.divs d (by rw [c.singleton];simp)

theorem steps_one (c : UnitStep R d) (k : Nat) : k ∈ R.S ↔ k=1 := by
  rw [c.steps]
  omega

theorem width (c : UnitStep R d) : R.w=1 := (c.steps_one _).mp R.largest

theorem input (c : UnitStep R d) :
    k ∈ R.inputs n ↔ ∃ q, 0<q ∧ n=d*q ∧ R.value q=k := by
  have hd := c.divisor
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,em,_,hn,divs,he⟩ := mem_divisions.mp hq
    rw [c.singleton,List.mem_singleton] at em
    subst e
    have eq : n=d*q := by rw [← he,Nat.mul_div_cancel' divs]
    refine ⟨q,?_,eq,rfl⟩
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at eq;omega
    omega
  · rintro ⟨q,hq,rfl,rfl⟩
    exact List.mem_map.mpr ⟨q,mem_divisions.mpr
      ⟨d,by rw [c.singleton];simp,hd,Nat.mul_pos (by omega) hq,
        Nat.dvd_mul_right _ _,Nat.mul_div_cancel_left _ (by omega)⟩,rfl⟩

theorem next_free (c : UnitStep R d) (div : d ∣ n) : k ∉ R.inputs (n+1) := by
  intro p
  obtain ⟨q,_,eq,_⟩ := c.input.mp p
  have dvd : d ∣ n+1 := by rw [eq];exact Nat.dvd_mul_right _ _
  have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_iff_right div).mpr dvd)
  have := c.divisor
  omega

theorem reach (c : UnitStep R d) :
    k ∈ (R.S.map (fun s => f (n+1-s)) ++ R.inputs (n+1)) ↔
      f n=k ∨ k ∈ R.inputs (n+1) := by
  simp [List.mem_map,c.steps_one]

theorem outcome (c : UnitStep R d) (hf : R.Follows a f) (le : a≤n) :
    f (n+1)=0 ↔ f n ≠ 0 ∧ 0 ∉ R.inputs (n+1) := by
  rw [hf _ (by rw [c.width];omega),mex_eq_zero_iff]
  exact not_congr c.reach |>.trans not_or

theorem gap (c : UnitStep R d) (k : Nat) :
    ∃ q, k<q ∧ q≤k+3 ∧ R.value q=0 := by
  have h := (R.true_legal 0).1
  by_cases z : R.value (k+1)=0
  · exact ⟨_,by omega,by omega,z⟩
  by_cases z' : R.value (k+2)=0
  · exact ⟨_,by omega,by omega,z'⟩
  have mem : 0 ∈ R.inputs (k+2) := by
    apply Classical.byContradiction
    exact fun no => z' ((c.outcome h (Nat.zero_le (k+1))).mpr ⟨z,no⟩)
  obtain ⟨q,_,e,_⟩ := c.input.mp mem
  have div : d ∣ k+2 := by rw [e];exact Nat.dvd_mul_right _ _
  exact ⟨k+3,by omega,by omega,(c.outcome h (Nat.zero_le _)).mpr ⟨z',c.next_free div⟩⟩

theorem reset (c : UnitStep R d) (hf : R.Follows a f) (hg : R.Follows a g)
    (after : a<d*q) (z : R.value q=0) (late : d*q<n) : f n=g n := by
  have hd := c.divisor
  have pos : 0<q := by
    by_cases eq : q=0
    · rw [eq,Nat.mul_zero] at after;omega
    omega
  have mem : 0 ∈ R.inputs (d*q) := c.input.mpr ⟨q,pos,rfl,z⟩
  have zero (v : Nat → Nat) (hv : R.Follows a v) : v (d*q+1)=0 := by
    rw [c.outcome hv (by omega)]
    refine ⟨?_,c.next_free (Nat.dvd_mul_right _ _)⟩
    intro bad
    have e := (c.outcome hv (by omega : a≤d*q-1)).mp
    rw [Nat.sub_add_cancel (by omega : 1≤d*q)] at e
    exact (e bad).2 mem
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n=d*q
    · rw [eq,zero f hf,zero g hg]
    rw [hf _ (by rw [c.width];omega),hg _ (by rw [c.width];omega)]
    have prev : R.S.map (fun s => f (n+1-s)) = R.S.map (fun s => g (n+1-s)) := by
      apply List.map_congr_left
      intro s e
      rw [(c.steps_one s).mp e,Nat.add_sub_cancel,ih (by omega)]
    rw [prev]

theorem upper (c : UnitStep R d) : R.PaperBound (3*d+1) := by
  refine ⟨by rw [c.width];omega,?_⟩
  intro a f g hf hg m l _
  obtain ⟨q,lo,hi,z⟩ := c.gap (a/d)
  have pos := c.divisor
  have e := Nat.div_add_mod a d
  have r := Nat.mod_lt a (by omega : 0<d)
  have v := Nat.mul_le_mul_left d lo
  have w := Nat.mul_le_mul_left d hi
  rw [Nat.mul_succ] at v
  rw [Nat.mul_add] at w
  exact c.reset hf.1 hg.1 (by omega) z (by omega)

end UnitStep

end IMark.Driven.IntervalSteps
