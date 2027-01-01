import IMark.Research.ScaleChangeCounts

/-!
# Which statistics can be read from directed changes?

In each game the losing centres, the marked samples and the directed
changes have positive lower density simultaneously. They also have
interior of the significand limit set simultaneously in every fixed
base greater than one. The change direction can be fixed in the latter
statement. No assumption about synchronization is made.

Only in base three do we invoke the separate theorem that centre
interior is equivalent to pointwise convergence.
-/

namespace IMark.Long.ScaleChange

open Rank IMark.Ternary

variable {u v b : Nat}

private theorem pass_density (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (A B D E : Nat) (ha : 0 < A) (hb : 0 < B)
    (step : ∀ N, tally P N ≤ D+A*tally Q (B*N+E)) (dense : LowerDensity P) :
    LowerDensity Q := by
  obtain ⟨C,S,hc,bound⟩ := dense
  let K := S+2*(C*D)+E+B
  refine ⟨(B+1)*(2*(C*A)),K*B+E,
    Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (Nat.mul_pos hc ha)),?_⟩
  intro M hM
  let N := (M-E)/B
  have large : K ≤ N := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have lo : B*N ≤ M-E := Nat.mul_div_le _ _
  have hi : M-E < B*(N+1) := Nat.lt_mul_div_succ _ hb
  rw [Nat.mul_succ] at hi
  have upper : M ≤ (B+1)*N := by rw [Nat.succ_mul]; unfold K at large; omega
  have mono : tally Q (B*N+E) ≤ tally Q M := by
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro i hi
    obtain ⟨mem,p⟩ := List.mem_filter.mp hi
    have := List.mem_range.mp mem
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),p⟩
  have cut := Nat.le_trans (bound N (by unfold K at large; omega))
    (Nat.mul_le_mul_left C (Nat.le_trans (step N)
      (Nat.add_le_add_left (Nat.mul_le_mul_left A mono) D)))
  rw [Nat.mul_add,← Nat.mul_assoc C A] at cut
  rw [Nat.mul_assoc (B+1),Nat.mul_assoc 2]
  apply Nat.le_trans upper
  apply Nat.mul_le_mul_left
  unfold K at large
  omega

theorem centres_density_iff_sample (g : Star u v) :
    LowerDensity (Centre u v) ↔ LowerDensity (Signal u) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨pass_density _ _ 11836 4 720 1864 (by decide) (by decide) from_centres14,
      pass_density _ _ 156 6 0 22 (by decide) (by decide)
        (fun N => by rw [Nat.zero_add]; exact to_centres14 N)⟩
  exact ⟨pass_density _ _ 432 2 288 55 (by decide) (by decide) from_centres23,
    pass_density _ _ 1440 6 0 119 (by decide) (by decide)
      (fun N => by rw [Nat.zero_add]; exact to_centres23 N)⟩

theorem centres_density_iff (g : Star u v) :
    LowerDensity (Centre u v) ↔ LowerDensity (Leave u) :=
  (centres_density_iff_sample g).trans (density_iff (by unfold Star at g; omega))

private theorem from_sample {P : Nat → Prop} (g : Star u v) (hb : 1 < b)
    (full : IMark.GrowthScale.Interior b P) (incl : ∀ n, P n → Rare u n) :
    IMark.GrowthScale.Interior b (Centre u v) := by
  apply full.rational (N := 1) (D := 216) (E := 241) hb
  intro n hn hit
  obtain ⟨d,x,hd,z,lo,hi⟩ := reverse g hn (incl n hit)
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  have := choice_bounds hu hd
  have cap : radius u ≤ 120 ∧ 4-u+2*radius u ≤ 242 := by unfold radius; split <;> omega
  exact ⟨6,d,x,by decide,by decide,by omega,by omega,z,by omega,by omega⟩

theorem centres_interior_iff_sample (g : Star u v) (hb : 1 < b) :
    IMark.GrowthScale.Interior b (Centre u v) ↔ IMark.GrowthScale.Interior b (Rare u) := by
  refine ⟨fun full => ?_,fun full => from_sample g hb full (fun _ z => z)⟩
  apply full.rational (N := 720) (D := 864) (E := 373248) hb
  intro x hx z
  obtain ⟨a,r,y,ha,ua,hr,_,h,l,t⟩ := project g hx z
  exact ⟨a,r,y,ha,ua,by omega,by omega,h,l,t⟩

theorem centres_interior_iff (g : Star u v) (hb : 1 < b) :
    IMark.GrowthScale.Interior b (Centre u v) ↔ IMark.GrowthScale.Interior b (Drop u) := by
  refine ⟨fun full => ?_,fun full => from_sample g hb full (fun _ z => z.1)⟩
  apply full.rational (N := 720) (D := 124416) (E := error) hb
  intro x hx z
  obtain ⟨a,r,_,_,m,ha,ua,hr,he,hd,_,eq,h⟩ := locate g hx z
  exact ⟨a,r,m,ha,ua,by omega,by omega,h.drop hd,by omega,by omega⟩

theorem centres_interior_iff_directed (g : Star u v) (hb : 1 < b) :
    IMark.GrowthScale.Interior b (Centre u v) ↔
      ∃ d, (d = 2 ∨ d = 3) ∧ IMark.GrowthScale.Interior b (Directed u d) := by
  constructor
  · intro full
    have h := (centres_interior_iff g hb).mp full
    have cover (n : Nat) (hit : Drop u n) :
        ∃ i, i < 2 ∧ Directed u (i+2) n := by
      obtain ⟨d,hd,e⟩ := hit.direction
      rcases hd with rfl|rfl
      · exact ⟨0,by decide,e⟩
      exact ⟨1,by decide,e⟩
    obtain ⟨i,hi,e⟩ := h.piece hb (fun i => Directed u (i+2)) cover
    exact ⟨i+2,by omega,e⟩
  rintro ⟨d,_,h⟩
  exact from_sample g hb h (fun _ z => z.1)

end IMark.Long.ScaleChange
