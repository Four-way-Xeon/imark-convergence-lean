import IMark.Research.ScaleChangeRoute
import IMark.Research.ScaleChangeDensity

/-!
# A fixed direction on a ternary interval of limit points

For either game, pointwise convergence implies that one fixed change
direction, 2 or 3, occurs at arbitrarily large ternary scales in every
open subinterval of some interval. A finite colouring of the sample
numbers is allowed as well. The converse follows from a single late
change at each threshold.

The theorem does not assert pointwise or uniform convergence.
-/

namespace IMark.Long.ScaleChange

open Rank IMark.Ternary

variable {u v K d : Nat}

private theorem lift_interior {P Q : Nat → Prop} (h : Interior P)
    (incl : ∀ n, P n → Q n) : Interior Q := by
  obtain ⟨a,b,ha,hb,hit⟩ := h
  refine ⟨a,b,ha,hb,?_⟩
  intro r l t lo lt hi N
  obtain ⟨k,hk,x,left,right,e⟩ := hit r l t lo lt hi N
  exact ⟨k,hk,x,left,right,incl x e⟩

theorem coloured (g : Star u v) (pw : Pointwise u v)
    (colour : Nat → Nat) (few : ∀ m, colour m < K) :
    ∃ d z, (d = 2 ∨ d = 3) ∧ z < K ∧
      Interior (fun m => Directed u d m ∧ colour m = z) := by
  obtain ⟨a,r,e,d,z,ha,ua,hr,he,hd,hz,h⟩ := fixed g pw (fun _ => colour) (fun _ => few)
  refine ⟨d,z,hd,hz,?_⟩
  have full : IMark.GrowthScale.Interior 3 (Link u v a r e d (fun _ => colour) z) := h
  apply full.rational (N := 0) (D := 124416) (E := error) (by decide)
  rintro x _ ⟨_,m,_,eq,hit,tag⟩
  exact ⟨a,r,m,ha,ua,by omega,by omega,⟨hit,tag⟩,by omega,by omega⟩

private theorem of_directed {P : Nat → Prop} (g : Star u v)
    (hd : d = 2 ∨ d = 3) (h : Interior P) (incl : ∀ m, P m → Directed u d m) :
    Pointwise u v := by
  apply (pointwise_iff g).mpr
  intro N
  obtain ⟨m,hm,p⟩ := Train.visits_late h (N+1)
  exact ⟨m,hm,(incl m p).drop hd⟩

theorem pointwise_iff_directed (g : Star u v) :
    Pointwise u v ↔ ∃ d, (d = 2 ∨ d = 3) ∧ Interior (Directed u d) := by
  constructor
  · intro pw
    obtain ⟨d,_,hd,_,h⟩ := coloured g pw (K := 1) (fun _ => 0) (fun _ => by decide)
    exact ⟨d,hd,lift_interior h (fun _ z => z.1)⟩
  rintro ⟨_,hd,h⟩
  exact of_directed g hd h (fun _ z => z)

theorem pointwise_iff_residue (g : Star u v) (hk : 0 < K) :
    Pointwise u v ↔ ∃ d z, (d = 2 ∨ d = 3) ∧ z < K ∧
      Interior (fun m => Directed u d m ∧ m%K = z) := by
  refine ⟨fun pw => coloured g pw (fun m => m%K) (fun m => Nat.mod_lt m hk),?_⟩
  rintro ⟨_,_,hd,_,h⟩
  exact of_directed g hd h (fun _ z => z.1)

theorem pointwise_iff_interior (g : Star u v) :
    Pointwise u v ↔ Interior (Drop u) := by
  constructor
  · intro pw
    obtain ⟨_,hd,h⟩ := (pointwise_iff_directed g).mp pw
    exact lift_interior h (fun _ z => z.drop hd)
  intro h
  apply (pointwise_iff g).mpr
  exact fun N => Train.visits_late h (N+1)

/-- The sampled sets have either finitely many elements or an interval
of ternary limit points. -/
theorem pointwise_iff_sample (g : Star u v) : Pointwise u v ↔ Interior (Rare u) := by
  refine ⟨fun pw => lift_interior ((pointwise_iff_interior g).mp pw) (fun _ z => z.1),?_⟩
  intro full
  apply (pointwise_iff g).mpr
  intro N
  obtain ⟨n,lo,hit⟩ := Train.visits_late full (N+1)
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  obtain ⟨m,check,drop⟩ := detect hu (by omega) hit
  exact ⟨m,Nat.le_trans lo check.bounds.1,drop⟩

theorem pointwise_iff_mismatch (g : Star u v) : Pointwise u v ↔ Interior (Diff u) := by
  refine ⟨fun pw => lift_interior ((pointwise_iff_interior g).mp pw) (fun _ z => z.diff),?_⟩
  intro full
  exact (pointwise_iff_diff g).mpr fun N => Train.visits_late full (N+1)

/-- One fixed affine equation and colour suffice in the converse too. -/
theorem fixed_iff (g : Star u v) (colour : Nat → Nat → Nat)
    (few : ∀ x m, colour x m < K) :
    Pointwise u v ↔ ∃ a r e d z, 1 ≤ a ∧ a ≤ 124416 ∧ (r = 36 ∨ r = 432) ∧
      e ≤ 2*error ∧ (d = 2 ∨ d = 3) ∧ z < K ∧ Interior (Link u v a r e d colour z) := by
  refine ⟨fun pw => fixed g pw colour few,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩
  exact (Stars.pointwise_iff_interior g).mpr (lift_interior h (fun _ z => z.1))

end IMark.Long.ScaleChange
