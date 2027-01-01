import IMark.Research.RayCatalog14

/-!
# Primitive odd labels for arbitrary first-game tails

A label is extracted from a late event, then tested against the earlier
one-way inheritance law. This gives a smaller bound for the labels than
the starting index needed for the two-way law.
-/

namespace IMark.Long.SparseWaves.RayCode14

variable {Z : Nat → Prop} {B n r : Nat}

def labels (Z : Nat → Prop) (B r : Nat) :=
  ¬ 3 ∣ r ∧ ∃ j, 2600*B ≤ 3^j*r ∧ event Z (3^j*r)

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

theorem descend (h : Tail Z B) (hn : 17*B ≤ n) (q : event Z n) :
    3 ∣ n ∧ event Z (n/3) := by
  obtain ⟨d,e⟩ := (Certificate.at_center h (x := 5*n) (by omega) (by omega)).1 q
  exact ⟨by omega,by unfold event; rwa [show 5*(n/3)=5*n/3 by omega]⟩

theorem lift_event (h : Tail Z B) (hn : 2600*B ≤ n) (j : Nat) :
    event Z (3^j*n) ↔ event Z n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have := big n j
    constructor
    · intro q
      apply ih.mp
      have p := (h.descend (by omega) q).2
      rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at p
    · exact fun q => h.propagate (by omega) (ih.mpr q)

theorem catalog (h : Tail Z B) : Catalog (labels Z B) (17*B) where
  primitive _ p := p.1
  odd r p := by
    obtain ⟨_,j,hj,q⟩ := p
    exact fun d => h.odd hj q (Nat.dvd_trans d (Nat.dvd_mul_left _ _))
  bound r p := by
    obtain ⟨d,j,_,q⟩ := p
    by_cases high : 17*B ≤ r
    · have no (k : Nat) : ¬ event Z (3^k*r) := by
        induction k with
        | zero =>
          rw [Nat.pow_zero,Nat.one_mul]
          exact fun y => d (h.descend high y).1
        | succ k ih =>
          rw [Nat.pow_succ',Nat.mul_assoc]
          intro y
          have := big r k
          have w := (h.descend (by omega) y).2
          rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at w
          exact ih w
      exact False.elim (no j q)
    · omega

theorem recover_event (h : Tail Z B) (hn : 2600*B ≤ n) :
    events (labels Z B) (5*n) ↔ event Z n := by
  have := h.large
  constructor
  · rintro ⟨r,⟨_,k,hk,q⟩,j,e⟩
    have eq : n=3^(j+2)*r := by
      rw [Nat.mul_left_comm] at e
      rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,show (3:Nat)^2=9 by decide]
      omega
    have z := (h.lift_event hk (j+2)).mpr q
    rw [Nat.mul_left_comm,← eq] at z
    exact (h.lift_event hn k).mp z
  · intro p
    obtain ⟨d,q⟩ := h.descend (by omega) p
    have e := (h.descend (by omega) q).1
    obtain ⟨r,j,hr,t⟩ := strip_three (n := n/3/3) (by omega)
    have eq : 3^(j+2)*r=n := by
      rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,show (3:Nat)^2=9 by decide,← t]
      omega
    refine ⟨r,⟨hr,j+2,by omega,by rwa [eq]⟩,j,?_⟩
    rw [Nat.mul_left_comm _ 45,← t]
    omega

end Tail
end IMark.Long.SparseWaves.RayCode14
