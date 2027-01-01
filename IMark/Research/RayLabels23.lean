import IMark.Research.RaySources23

/-!
# Recovering the finite catalogue from the left exceptions

The local source bounds imply that an event at 10*n is inherited
exactly from a third for every n at least 210*B. Removing factors
of three gives a canonical bounded set of labels.
-/

namespace IMark.Long.SparseWaves.RayCode23

variable {Z : Nat → Prop} {B n x r : Nat}

def marked (Z : Nat → Prop) (n : Nat) := Z (10*n-1)

/-- Each label names a ternary progression, independent of where
the first reliable member happens to lie. -/
def labels (Z : Nat → Prop) (B r : Nat) :=
  ¬ 3 ∣ r ∧ ∃ j, 210*B ≤ 3^j*r ∧ marked Z (3^j*r)

private theorem strip_three (hn : 0 < n) : ∃ r j, ¬ 3 ∣ r ∧ n=3^j*r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases d : 3 ∣ n
    · obtain ⟨r,j,h,e⟩ := ih (n/3) (by omega) (by omega)
      refine ⟨r,j+1,h,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← e]
      omega
    · exact ⟨n,0,d,by simp⟩

private theorem big (n j : Nat) : n ≤ 3^j*n :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

namespace Tail

theorem marked_iff (h : Tail Z B) (hn : 210*B ≤ n) :
    marked Z n ↔ 3 ∣ n ∧ marked Z (n/3) := by
  unfold marked
  rw [h.even_law (x := 10*n) (by omega) (by omega)]
  constructor
  · rintro ⟨d,p⟩
    exact ⟨by omega,by rwa [show 10*(n/3)=10*n/3 by omega]⟩
  · rintro ⟨d,p⟩
    exact ⟨by omega,by rwa [show 10*n/3=10*(n/3) by omega]⟩

private theorem lift_mark (h : Tail Z B) (hn : 210*B ≤ n) (j : Nat) :
    marked Z (3^j*n) ↔ marked Z n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have := big n j
    rw [h.marked_iff (by omega),Nat.mul_div_cancel_left _ (by decide : 0 < 3),
      and_iff_right (Nat.dvd_mul_right 3 _),ih]

theorem catalog (h : Tail Z B) : Catalog (labels Z B) (210*B) where
  primitive _ p := p.1
  bound r p := by
    obtain ⟨d,j,_,z⟩ := p
    by_cases lo : 210*B ≤ r
    · exact False.elim (d (((h.marked_iff lo).mp ((h.lift_mark lo j).mp z)).1))
    · omega
  apart r p q := by
    obtain ⟨_,j,hj,z⟩ := p
    obtain ⟨_,k,hk,w⟩ := q
    have e := (h.lift_mark hj k).mpr z
    have f := (h.lift_mark hk j).mpr w
    have t : 3^j*(3^k*(2*r)) = 2*(3^k*(3^j*r)) := by
      rw [Nat.mul_left_comm (3^j) (3^k),Nat.mul_left_comm (3^j) 2,
        Nat.mul_left_comm (3^k) 2]
    rw [t] at f
    have := big (3^j*r) k
    unfold marked at e f
    exact h.separated (by omega) (by omega) f (by
      rw [show 10*(2*(3^k*(3^j*r)))/2=10*(3^k*(3^j*r)) by omega]
      exact e)

theorem recover_mark (h : Tail Z B) (hn : 1890*B ≤ n) :
    events (labels Z B) (10*n) ↔ marked Z n := by
  have := h.large
  constructor
  · rintro ⟨r,⟨_,k,hk,q⟩,j,e⟩
    have eq : n=3^(j+2)*r := by
      rw [Nat.mul_left_comm] at e
      rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm]
      rw [show (3:Nat)^2=9 by decide]
      omega
    have z := (h.lift_mark hk (j+2)).mpr q
    rw [Nat.mul_left_comm,← eq] at z
    exact (h.lift_mark (by omega) k).mp z
  · intro p
    obtain ⟨d,q⟩ := (h.marked_iff (by omega)).mp p
    obtain ⟨e,w⟩ := (h.marked_iff (by omega)).mp q
    obtain ⟨r,j,hr,t⟩ := strip_three (n := n/3/3) (by omega)
    refine ⟨r,⟨hr,j,by omega,by rwa [← t]⟩,j,?_⟩
    rw [Nat.mul_left_comm _ 90,← t]
    omega

/-- The exact arithmetic description of every sufficiently late
even-centre exception in heap coordinates. -/
theorem recover_even (h : Tail Z B) (hx : 18900*B ≤ x) (hd : 5 ∣ x) :
    events (labels Z B) x ↔ 2 ∣ x ∧ Z (x-1) := by
  by_cases d : 2 ∣ x
  · have t := h.recover_mark (n := x/10) (by omega)
    unfold marked at t
    rw [show 10*(x/10)=x by omega] at t
    exact t.trans (and_iff_right d).symm
  · exact iff_of_false (fun e => by have := h.catalog.family.shape _ e; omega)
      (fun e => d e.1)

end Tail

end IMark.Long.SparseWaves.RayCode23
