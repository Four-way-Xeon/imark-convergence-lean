import IMark.Research.Transfer14FrontTriple
import IMark.Research.ScaleTransfer

/-!
# Ternary limit intervals for consecutive losing multiples of five

A late centre can be explained by inheritance from the preceding
ternary scale or by a nearby triple on one of 25 quotient rows.
Stopping points keep the whole normalized interval. Passing to the
nearby triples may change the interval.
-/

namespace IMark.Long.Train

open Rank

variable {u v N E D : Nat} {P Q : Nat → Prop}

/-- A reusable one-step test. Only centre hits which cannot be
inherited from the ceiling of the third need a witness on another row. -/
theorem projected_interior (g : Star u v) (pw : Pointwise u v)
    (take : ∀ n, N ≤ n → value u v (5*n) = 0 →
      ¬ (n%3 ≠ 0 ∧ value u v (5*((n+2)/3)) = 0) →
      ∃ d m, 0 < d ∧ d ≤ D ∧ Q m ∧ n/d ≤ m+E ∧ m ≤ n/d+E) :
    IMark.Ternary.Interior Q := by
  have p : IMark.GrowthScale.Interior 3 (fun n => value u v (5*n) = 0) :=
    (Stars.pointwise_iff_interior g).mp pw
  apply (p.stop (by decide)).near (N := N) (D := D) (E := (E+1)*D) (by decide)
  rintro x hx ⟨px,no⟩
  obtain ⟨d,m,hd,up,qm,lo,hi⟩ := take x hx px no
  have bound := Nat.mul_le_mul_left (E+1) up
  rw [Nat.succ_mul] at bound
  refine ⟨d,m,hd,up,qm,?_,?_⟩
  · have lt := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_of_le lo)
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_comm m d] at lt
    omega
  · have le := Nat.mul_le_mul_right d hi
    rw [Nat.add_mul,Nat.mul_comm m d] at le
    have := Nat.div_mul_le_self x d
    omega

theorem triple_interior (g : Star u v) (pw : Pointwise u v) :
    IMark.Ternary.Interior (Triple u v) := by
  apply projected_interior (N := 15552) (D := 1296) (E := 12) g pw
  intro n hn hit stop
  obtain ⟨r,m,hr,left,right,t⟩ := (cluster_or_third g hn hit).resolve_right stop
  have tab : ∀ i : Fin 25, scale i.val ≤ 1296 := by decide +kernel
  have hd : 0 < scale r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact ⟨scale r,m,hd,tab ⟨r,hr⟩,t,left,by omega⟩

/-- Interior implies unbounded visits, without an automaton or
a density hypothesis. -/
theorem visits_late (full : IMark.Ternary.Interior P) (N : Nat) :
    ∃ m, N ≤ m ∧ P m := by
  obtain ⟨a,c,ha,hc,hit⟩ := full
  obtain ⟨k,hk,m,lo,_,pm⟩ := hit 1 (3*a+1) (3*a+2) (by omega) (by omega) (by omega) N
  have := Nat.lt_pow_self (n := k) (by decide : 1 < 3)
  have := Nat.le_mul_of_pos_left (3^k) (by omega : 0 < 3*a+1)
  exact ⟨m,by omega,pm⟩

theorem pointwise_iff_triple_interior (g : Star u v) :
    Pointwise u v ↔ IMark.Ternary.Interior (Triple u v) :=
  ⟨triple_interior g,fun t => (pointwise_iff_triple g).mpr (visits_late t)⟩

theorem triple_infinite_iff_interior (g : Star u v) :
    (∀ N, ∃ m, N ≤ m ∧ Triple u v m) ↔ IMark.Ternary.Interior (Triple u v) :=
  (pointwise_iff_triple g).symm.trans (pointwise_iff_triple_interior g)

theorem coloured_triples (g : Star u v) (pw : Pointwise u v)
    (colour : Nat → Nat) (few : ∀ n, Triple u v n → colour n < D) :
    ∃ i, i < D ∧ IMark.Ternary.Interior (fun m => Triple u v m ∧ colour m = i) := by
  have h : IMark.GrowthScale.Interior 3 (Triple u v) := triple_interior g pw
  exact h.piece (D := D) (by decide) (fun i m => Triple u v m ∧ colour m = i)
    (fun n t => ⟨colour n,few n t,t,rfl⟩)

end IMark.Long.Train
