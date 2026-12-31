import IMark.Research.Neighbours23Return
import IMark.Research.TwoWindows

/-!
# Two common sampling windows for all divisors of a given modulus

Under the deep right-neighbour condition the same two physical centres
work for every sampling step dividing D. For each step, at most 2L
candidate starts exhibit at least L+1 distinct factors of length L.
The distance between the two centres is unrestricted.
-/

namespace IMark.Long.Neighbours23

open TwoWindows

variable {D T L N : Nat}

def sample (T n : Nat) : Prop := Z (T*n)

/-- The simultaneous split includes the two prescribed centre
outcomes and the exact sampled word to their right. -/
theorem Deep.sampling (h : Deep true) (hd : 0 < D) (N L : Nat) :
    ∃ x y, x < y ∧ D ∣ x ∧ D ∣ y ∧ Z x ∧ ¬ Z y ∧
      ∀ T, T ∣ D → N+L < x/T ∧ x/T < y/T ∧
        Twins (sample T) (x/T) (y/T) L ∧
        ∀ t, 0 < t → t < L → (sample T (x/T+t) ↔ sample T t) := by
  obtain ⟨x,hx,dx,zx,cx⟩ := h.multiples true hd (D*(N+L)) 0 (D*L+1)
  obtain ⟨y,hy,dy,ny,cy⟩ := h.multiples false hd x 0 (D*L+1)
  have hit := zx.mpr rfl
  have miss : ¬ Z y := fun z => by cases ny.mp z
  refine ⟨x,y,hy,dx,dy,hit,miss,?_⟩
  intro T ht
  have pos := Nat.pos_of_dvd_of_pos ht hd
  have le := Nat.le_of_dvd hd ht
  have tx := Nat.mul_div_cancel' (Nat.dvd_trans ht dx)
  have ty := Nat.mul_div_cancel' (Nat.dvd_trans ht dy)
  have left (t : Nat) (lo : 0 < t) (hi : t < L) :
      (sample T (x/T+t) ↔ sample T t) ∧ (sample T (y/T+t) ↔ sample T t) := by
    have small : T*t < D*L+1 :=
      Nat.lt_succ_of_le (Nat.mul_le_mul le (Nat.le_of_lt hi))
    unfold sample
    rw [Nat.mul_add,Nat.mul_add T (y/T),tx,ty]
    constructor
    · simpa only [Nat.zero_add] using cx.base _ (Nat.mul_pos pos lo) small
    · simpa only [Nat.zero_add] using cy.base _ (Nat.mul_pos pos lo) small
  refine ⟨?_,?_,⟨?_,?_⟩,fun t a b => (left t a b).1⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := T)
    rw [tx]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) hx
  · apply Nat.lt_of_mul_lt_mul_left (a := T)
    rwa [tx,ty]
  · unfold sample
    rw [tx,ty]
    exact fun e => miss (e.mp hit)
  · intro t a b
    exact (left t a b).1.trans (left t a b).2.symm

theorem Deep.two_windows (h : Deep true) (hd : 0 < D) (hl : 0 < L) (N : Nat) :
    ∃ x y, x < y ∧ D ∣ x ∧ D ∣ y ∧
      ∀ T, T ∣ D → N+L < x/T ∧ x/T < y/T ∧
        DiverseOn (sample T) (Crosses (x/T) (y/T) L) L := by
  obtain ⟨x,y,lt,dx,dy,_,_,pair⟩ := h.sampling hd N L
  refine ⟨x,y,lt,dx,dy,?_⟩
  intro T ht
  obtain ⟨a,b,w,_⟩ := pair T ht
  exact ⟨a,b,w.diverse hl (by omega) (by omega)⟩

/-- In particular, no sequence of positive multiples can have an
eventual period. This requires no common settling time. -/
theorem Deep.sampled_aperiodic (h : Deep true) (ht : 0 < T) {p : Nat} (hp : 0 < p)
    (N : Nat) : ∃ n, N < n ∧ ¬ (sample T n ↔ sample T (n+p)) := by
  obtain ⟨x,y,_,_,_,_,_,pair⟩ := h.sampling ht N (p+1)
  obtain ⟨a,b,w,_⟩ := pair T (Nat.dvd_refl _)
  by_cases e : sample T (x/T) ↔ sample T (x/T+p)
  · refine ⟨y/T,by omega,?_⟩
    intro f
    exact w.1 ((e.trans (w.2 p hp (by omega))).trans f.symm)
  · exact ⟨x/T,by omega,e⟩

end IMark.Long.Neighbours23
