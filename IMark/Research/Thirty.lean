import IMark.Research.SparseSix
import IMark.Research.TripleBands
import IMark.Research.TripleInterior

/-!
# Replacing five by thirty in the pointwise criterion

The short local projection gives a nearby centre with index divisible
by six. It follows that all four steps 5, 10, 15 and 30 give the same
infinite test. The density bound requires a uniform convergence bound.
-/

namespace IMark.Long.Train

open Rank IMark.Ternary

variable {u v c d n : Nat}

def Six (u v m : Nat) := 6 ∣ m ∧ value u v (5*m) = 0

instance : DecidablePred (Six u v) := fun m => by unfold Six; infer_instance

theorem locates_six (g : Star u v) : Bands.Locates u v (Six u v) := by
  intro n hn hit
  rcases six_short_or_third g hn hit with h|h
  · obtain ⟨r,m,hr,_,l,r',z⟩ := h
    exact .inl ⟨r,m,hr,by omega,by omega,z⟩
  exact .inr h

/-- Forcing interior in the actual multiplier m in 30*m. -/
theorem thirty_interior (g : Star u v) (pw : Pointwise u v) :
    Interior (fun m => value u v (30*m) = 0) := by
  apply projected_interior (N := 15552) (D := 2592) (E := 2) g pw
  intro n hn hit stop
  obtain ⟨r,m,_,size,lo,hi,⟨t,rfl⟩,p⟩ :=
    (six_short_or_third g hn hit).resolve_right stop
  have pos : 0 < scale r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨scale r*6,t,by omega,by omega,by rwa [← Nat.mul_assoc] at p,?_,?_⟩ <;>
    rw [← Nat.div_div_eq_div_mul] <;> omega

/-- One finite predicate for arbitrarily late hits at four steps. -/
theorem step_interior (g : Star u v) (pw : Pointwise u v) (hd : d ∣ 30) :
    Interior (fun m => value u v (d*m) = 0) := by
  obtain ⟨t,dt⟩ := hd
  have ht : 0 < t := by
    by_cases e : t = 0
    · rw [e,Nat.mul_zero] at dt; omega
    omega
  have dense : IMark.GrowthScale.Interior 3 (fun m => value u v (30*m) = 0) :=
    thirty_interior g pw
  apply dense.dilate (Q := fun m => value u v (d*m) = 0) (by decide) ht
  intro x hx
  rwa [← Nat.mul_assoc,← dt]

theorem pointwise_iff_step (g : Star u v) (h5 : 5 ∣ d) (hd : d ∣ 30) :
    Pointwise u v ↔ ∀ N, ∃ n, N ≤ n ∧ value u v (d*n) = 0 := by
  refine ⟨fun pw => visits_late (step_interior g pw hd),?_⟩
  intro often
  apply (Stars.pointwise_iff_five g).mpr
  intro N
  obtain ⟨n,hn,p⟩ := often N
  have h := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 30)
  exact ⟨d*n,Nat.le_trans hn (Nat.le_mul_of_pos_left _ h),
    Nat.dvd_trans h5 (Nat.dvd_mul_right _ _),p⟩

theorem pointwise_iff_step_interior (g : Star u v) (h5 : 5 ∣ d) (hd : d ∣ 30) :
    Pointwise u v ↔ Interior (fun m => value u v (d*m) = 0) :=
  ⟨fun pw => step_interior g pw hd,
   fun full => (pointwise_iff_step g h5 hd).mpr (visits_late full)⟩

theorem pointwise_iff_thirty (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ n, N ≤ n ∧ value u v (30*n) = 0 :=
  pointwise_iff_step g (by decide) (by decide)

/-- The count is among multipliers of thirty, starting at zero. -/
theorem count_thirty (g : Star u v) (hc : PaperBound u v c) (N : Nat) :
    6*N/Bands.width v c ≤ tally (fun m => value u v (30*m) = 0) N := by
  have lower := (locates_six g).count g hc (6*N)
  let src := (List.range (6*N)).filter (fun n => decide (Six u v n))
  let dst := (List.range N).filter (fun n => decide (value u v (30*n) = 0))
  have nd : src.Nodup := List.nodup_range.filter _
  have sub : src ⊆ dst.map (fun m => 6*m) := by
    intro x hx
    obtain ⟨h,z⟩ := List.mem_filter.mp hx
    obtain ⟨⟨m,rfl⟩,p⟩ := of_decide_eq_true z
    have := List.mem_range.mp h
    refine List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
    rw [← Nat.mul_assoc] at p
    exact decide_eq_true p
  have size := nd.length_le_of_subset sub
  rw [List.length_map] at size
  exact Nat.le_trans lower size

end IMark.Long.Train
