import IMark.Research.Cascade23

/-!
# Adjacent-level alignment with a quadratic budget

Keep the same projection radius 13002·3^T at all T+1 levels.
At each new level only two neighbouring anchors need to be
compared. The accumulated displacement never enters the spacing
test. This permits the scale 3^T to be proportional to k.
-/

namespace IMark.Long.Cascade.Quadratic23

open Finite23 (P span power lift)
open Mantissa Waves23 Paired23

variable {n k B T h m H a x y : Nat}

abbrev rad (T : Nat) := 13002*3^T

/-- All data for one fixed height T. -/
structure Band (n k T : Nat) : Prop where
  start : P n
  enough : 100 ≤ span k
  room : 100*span k ≤ 3^T
  size : ∀ h, h ≤ T → 1000000*3^T ≤ n/3^h
  clear : ∀ h, h ≤ T → ∀ m, Near m (n/3^h) (3^T) → ClearHalf 2 3 (rad T) m
  gap : ∀ a, (a=1 ∨ a=2) → ∀ h, h ≤ T → ∀ x, Near x (a*(n/3^h)) (3^T) →
    ∃ y, x ≤ y ∧ y+100 ≤ x+span k ∧ ∀ z, y ≤ z → z ≤ y+100 → ¬ P z

theorem band (big : B ≤ n) (p : P n) (hk : 1 ≤ k)
    (room : 100*span k ≤ 3^T) (budget : 1000000*(3^T)^2 ≤ B)
    (no : ¬ Back P n B) (none : ¬ Crowd P n k B) : Band n k T := by
  have small : 100 ≤ span k := by unfold span;omega
  have bound {h d : Nat} (le : h ≤ T) (hd : d ≤ 1000000*3^T) : 3^h*d ≤ B := by
    have e := Nat.mul_le_mul (power le) hd
    rw [Nat.mul_left_comm (3^T) 1000000,← Nat.pow_two] at e
    exact Nat.le_trans e budget
  have size (h : Nat) (le : h ≤ T) : 1000000*3^T ≤ n/3^h := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 3))).mpr
    rw [Nat.mul_comm]
    exact Nat.le_trans (bound le (Nat.le_refl _)) big
  have project {a h x : Nat} (ha : a=1 ∨ a=2) (le : h ≤ T)
      (here : Near x (a*(n/3^h)) (2*3^T)) : Near (3^h*x) (a*n) (B/2) := by
    have e := lift ha here
    have u : 3^h*(2*3^T+2) ≤ B/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [Nat.mul_assoc]
      exact bound le (by omega)
    unfold Near at e ⊢
    omega
  refine ⟨p,small,room,size,?_,?_⟩
  · intro h le m loc
    have f := project (a := 1) (x := m) (.inl rfl) le (by unfold Near at *;omega)
    rw [Nat.one_mul] at f
    have := size h le
    apply Cascade.clear game23 no _ _ _ f
    · unfold rad;omega
    · exact bound le (by unfold rad;omega)
    unfold Near rad at *
    omega
  intro a ha h le x loc
  apply Classical.byContradiction
  intro bad
  apply none
  have top : 3^h ≤ B := by simpa using bound le (by omega : 1 ≤ 1000000*3^T)
  apply Crowd.of_intervals (x := x) ha top
  · intro y lo hi
    have e := project (x := y) ha le (by unfold Near span at *;omega)
    unfold Near at e ⊢
    omega
  intro j hj
  apply Classical.byContradiction
  intro absent
  exact bad ⟨x+200000000000000*j,by omega,by unfold span;omega,
    fun z lo hi hit => absent ⟨z,lo,by omega,hit⟩⟩

private theorem first {Q : Nat → Prop} (lo : x ≤ y) (hit : Q y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ Q z ∧ ∀ w, x ≤ w → w < z → ¬ Q w := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : ∃ z, x ≤ z ∧ z < y ∧ Q z
    · obtain ⟨z,l,u,q⟩ := h
      obtain ⟨a,b,c,d,e⟩ := ih z u l q
      exact ⟨a,b,by omega,d,e⟩
    exact ⟨y,lo,by omega,hit,fun w l u p => h ⟨w,l,u,p⟩⟩

private theorem equal {d : Nat} (a : d ∣ x) (b : d ∣ y)
    (l : x < y+d) (r : y < x+d) : x = y := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have v := Nat.mul_le_mul_left d lt
    rw [Nat.mul_succ] at v
    omega
  · rw [eq]
  have v := Nat.mul_le_mul_left d gt
  rw [Nat.mul_succ] at v
  omega

namespace Band

variable (s : Band n k T)
include s

theorem zone (le : h ≤ T) (near : Near m (n/3^h) (3^T)) :
    Zone (5*(m/2)) (rad T) := by
  have z := s.clear h le m near
  have := z.1
  refine ⟨by omega,?_⟩
  intro y lo hi hd
  have d : 5 ∣ y := by omega
  obtain ⟨a,rfl⟩ := d
  exact z.2 a (by omega) (by omega)

theorem hit (le : h ≤ T) : ∃ m, n/3^h ≤ m ∧ m ≤ n/3^h+span k ∧ P m := by
  have r := s.room
  have w := s.enough
  induction h with
  | zero => exact ⟨n,by simp,by simp,s.start⟩
  | succ h ih =>
    obtain ⟨m,l,u,p⟩ := ih (by omega)
    obtain ⟨y,a,b,q⟩ := s.gap 1 (.inl rfl) h (by omega) (m+1) (by unfold Near;omega)
    obtain ⟨z,f,g,e,hp⟩ := first (Q := fun v => ¬ P v) a (q y (by omega) (by omega))
    have prev : P (z-1) := by
      by_cases eq : z=m+1
      · rwa [eq,Nat.add_sub_cancel]
      exact Classical.byContradiction (hp _ (by omega) (by omega))
    have row := s.clear h (by omega) z (by unfold Near;omega)
    have step := end_of_run game23 (by unfold rad;omega : 0 < rad T)
      (m := z-1) (by rwa [Nat.sub_add_cancel (by omega)]) prev
      (by rwa [Nat.sub_add_cancel (by omega)])
    rw [Nat.sub_add_cancel (by omega)] at step
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
    exact ⟨z/3,by omega,by omega,step.2⟩

theorem anchor (le : h ≤ T) :
    ∃ A, 2*3^T ∣ A ∧ Near A (n/3^h) (4*span k) ∧ Active (5*A) := by
  obtain ⟨m,l,u,p⟩ := s.hit le
  have room := s.room
  have enough := s.enough
  have size := s.size _ le
  obtain ⟨y,a,b,q⟩ := s.gap 1 (.inl rfl) h le (n/3^h-3*span k) (by unfold Near;omega)
  obtain ⟨z,f,g,e,hp⟩ := first (Q := P) (x := y) (by omega) p
  have far : y+100 < z := Nat.lt_of_not_ge fun he => q z f he e
  obtain ⟨A,d,lo,hi,hA⟩ := FirstEvent23.active
    (s.zone le (m := z) (by unfold Near;omega))
    (fun j hj hu => hp _ (by omega) (by omega)) e
  exact ⟨A,d,by unfold Near;omega,hA⟩

/-- Only a comparison with the next level is needed. -/
theorem climb : ∃ H, 0 < H ∧ 2*3^T ∣ H ∧ ∀ j, j ≤ T →
    Near (H*3^j) (n/3^(T-j)) (4*span k) ∧ Active (5*H*3^j) := by
  obtain ⟨H,d,near,hit⟩ := s.anchor (Nat.le_refl _)
  have room := s.room
  have size := s.size T (Nat.le_refl _)
  have enough := s.enough
  refine ⟨H,by unfold Near at near;omega,d,?_⟩
  intro j hj
  induction j with
  | zero => simpa using And.intro near hit
  | succ j ih =>
    have old := (ih (by omega)).1
    rw [show T-j=T-(j+1)+1 by omega,Nat.pow_succ,← Nat.div_div_eq_div_mul] at old
    obtain ⟨A,da,loc,e⟩ := s.anchor (by omega : T-(j+1) ≤ T)
    have same : H*3^(j+1)=A := by
      apply equal (Nat.dvd_mul_right_of_dvd d _) da
      all_goals
        rw [Nat.pow_succ,← Nat.mul_assoc]
        unfold Near at old loc
        omega
    rw [Nat.mul_assoc, same]
    exact ⟨loc,e⟩

end Band
end IMark.Long.Cascade.Quadratic23
