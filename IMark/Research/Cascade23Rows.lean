import IMark.Research.Cascade23Scope

/-!
# Recovering a finite run of aligned activity

The first gap to the right supplies an exact third. An empty cut to
the left gives 37 empty predecessors of a first hit. Each resulting
anchor is a multiple of a large power of three. Once returned to the
original scale all anchors lie in a shorter interval than that spacing.
-/

namespace IMark.Long.Cascade.Finite23

open Mantissa Waves23 Paired23

variable {n k h K x y m H : Nat}

private theorem earliest {Q : Nat → Prop} (lo : x ≤ y) (p : Q y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ Q z ∧ ∀ w, x ≤ w → w < z → ¬ Q w := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases old : ∃ z, x ≤ z ∧ z < y ∧ Q z
    · obtain ⟨z,l,u,q⟩ := old
      obtain ⟨a,b,c,d,e⟩ := ih z u l q
      exact ⟨a,b,by omega,d,e⟩
    exact ⟨y,lo,by omega,p,fun w l u q => old ⟨w,l,u,q⟩⟩

structure Rows (H K : Nat) : Prop where
  pos : 0 < H
  high : 40 ≤ K
  aligned : 2*3^(5*K) ∣ H
  zones : ∀ j, j ≤ 3*K → Zone (5*(H*3^j/2)) (radius K)
  active : ∀ j, j ≤ 3*K → Active (5*H*3^j)

namespace Scope

variable (s : Scope n k K)
include s

theorem width : 100*span k ≤ 3^(4*K) := Nat.le_trans s.spare (power (by omega))

theorem span_large : 100 ≤ span k := by
  have := s.pos
  unfold span
  omega

theorem base (lh : h ≤ 3*K) : 100*span k ≤ n/3^h :=
  Nat.le_trans s.spare (Nat.le_trans (power (by omega)) (s.big _ lh))

theorem zone (lh : h ≤ 3*K) (near : Near m (n/3^h) (3^(4*K))) :
    Zone (5*(m/2)) (radius K) := by
  have z := s.safe h lh m near
  have size := z.1
  refine ⟨by omega,?_⟩
  intro y lo hi hd
  have dv : 5 ∣ y := by omega
  obtain ⟨q,rfl⟩ := dv
  exact z.2 q (by omega) (by omega)

/-- A hit no farther than one search interval to the right of the
floor quotient exists at each of the indicated levels. -/
theorem hit (lh : h ≤ 3*K) :
    ∃ m, n/3^h ≤ m ∧ m ≤ n/3^h+span k ∧ P m := by
  have wid := s.width
  have len := s.span_large
  induction h with
  | zero => exact ⟨n,by simp,by simp,s.start⟩
  | succ h ih =>
    obtain ⟨m,l,u,p⟩ := ih (by omega)
    obtain ⟨y,a,b,q⟩ := s.gap 1 (.inl rfl) h (by omega) (m+1) (by unfold Near;omega)
    obtain ⟨z,f,g,e,first⟩ := earliest (Q := fun w => ¬ P w) a (q y (by omega) (by omega))
    have old : P (z-1) := by
      by_cases eq : z=m+1
      · rwa [eq,Nat.add_sub_cancel]
      exact Classical.byContradiction (first _ (by omega) (by omega))
    have clear := s.safe h (by omega) z (by unfold Near;omega)
    have step := end_of_run game23
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)) : 0 < radius K)
      (m := z-1) (by rwa [Nat.sub_add_cancel (by omega)]) old
      (by rwa [Nat.sub_add_cancel (by omega)])
    rw [Nat.sub_add_cancel (by omega)] at step
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
    exact ⟨z/3,by omega,by omega,step.2⟩

theorem anchor (lh : h ≤ 3*K) :
    ∃ A, 2*3^(5*K) ∣ A ∧ Near A (n/3^h) (4*span k) ∧ Active (5*A) := by
  obtain ⟨m,l,u,p⟩ := s.hit lh
  have wid := s.width
  have len := s.span_large
  have bas := s.base lh
  obtain ⟨y,a,b,q⟩ := s.gap 1 (.inl rfl) h lh (n/3^h-3*span k) (by unfold Near;omega)
  obtain ⟨z,f,g,e,first⟩ := earliest (Q := P) (x := y) (by omega) p
  have beyond : y+100 < z := Nat.lt_of_not_ge fun w => q z f w e
  have zone := s.zone lh (m := z) (by unfold Near;omega)
  obtain ⟨A,d,lo,hi,hA⟩ := FirstEvent23.active zone
    (fun j hj hu => first _ (by omega) (by omega)) e
  exact ⟨A,d,by unfold Near;omega,hA⟩

theorem align (lh : h ≤ 3*K) (close : Near m (n/3^h) (4*span k)) :
    Near (3^h*m) n (3^(4*K)) := by
  have lim : 4*span k+2 ≤ 3^K := by have := s.spare;have := s.span_large;omega
  have e := lift (h := h) (n := n) (a := 1) (x := m) (t := 4*span k) (.inl rfl)
    (by rwa [Nat.one_mul])
  have hi : 3^h*(4*span k+2) ≤ 3^(4*K) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ lim)
    rw [← Nat.pow_add]
    exact power (by omega)
  unfold Near at *
  omega

private theorem unique (a : 3^(5*K) ∣ x) (b : 3^(5*K) ∣ y)
    (p : Near x n (3^(4*K))) (q : Near y n (3^(4*K))) : x = y := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  have wide : 1000000*3^(4*K) ≤ 3^(5*K) := by
    simpa only [show K+4*K=5*K by omega] using expand s.height (4*K)
  have pos : 0 < 3^(4*K) := Nat.pow_pos (by decide)
  unfold Near at p q
  by_cases e : i=j
  · rw [e]
  rcases Nat.lt_or_gt_of_ne e with lo|lo
  · have le := Nat.mul_le_mul_left (3^(5*K)) (show i+1 ≤ j by omega)
    rw [Nat.mul_succ] at le
    omega
  have le := Nat.mul_le_mul_left (3^(5*K)) (show j+1 ≤ i by omega)
  rw [Nat.mul_succ] at le
  omega

theorem rows : ∃ H, Rows H K ∧
    ∀ j, j ≤ 3*K → Near (H*3^j) (n/3^(3*K-j)) (4*span k) := by
  obtain ⟨H,d,p,_⟩ := s.anchor (Nat.le_refl _)
  have positive : 0 < H := by
    have := s.base (Nat.le_refl _)
    have := s.span_large
    unfold Near at p
    omega
  have sel (j : Nat) (hj : j ≤ 3*K) :
      Near (H*3^j) (n/3^(3*K-j)) (4*span k) ∧ Active (5*H*3^j) := by
    obtain ⟨A,da,pa,ha⟩ := s.anchor (by omega : 3*K-j ≤ 3*K)
    have dv : 3^(5*K) ∣ 2*3^(5*K) := Nat.dvd_mul_left _ _
    have eq := s.unique
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_trans dv da) (3^(3*K-j)))
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_trans dv d) (3^(3*K)))
      (s.align (by omega) pa) (s.align (Nat.le_refl _) p)
    have rhs : 3^(3*K)*H = 3^(3*K-j)*(H*3^j) := by
      rw [Nat.mul_comm H,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hj]
    rw [rhs] at eq
    have rel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) eq
    rw [Nat.mul_assoc,← rel]
    exact ⟨pa,ha⟩
  refine ⟨H,⟨positive,s.height,d,?_,fun j hj => (sel j hj).2⟩,fun j hj => (sel j hj).1⟩
  intro j hj
  have clos := (sel j hj).1
  have := s.width
  exact s.zone (by omega : 3*K-j ≤ 3*K) (by unfold Near at *;omega)

end Scope
end IMark.Long.Cascade.Finite23
