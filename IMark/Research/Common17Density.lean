import IMark.Research.Common17
import IMark.Research.Mirror17Density
import IMark.Research.Sample30Density

/-!
# Both signs in the common progression under a uniform bound

In each game, count the indices n for which the heap 30*n+17 is
losing, and separately those for which it is winning. A uniform
bound implies positive lower density for both sets. Only one of
the two signs in each game needs the uniform bound hypothesis.
-/

namespace IMark.Long.Common17

open IMark.Ternary

variable {u v c : Nat}

instance (u v : Nat) : DecidablePred (Bit u v) := fun n => by unfold Bit; infer_instance

def Win (u v n : Nat) := ¬ Bit u v n

instance (u v : Nat) : DecidablePred (Win u v) := fun n => by unfold Win; infer_instance

private theorem baseline14 (N : Nat) :
    Baseline17.count 1 N = tally (Win 1 4) (N+1) := by
  unfold Baseline17.count Baseline17.samples tally
  congr 2

private theorem baseline23 (N : Nat) :
    Baseline17.count 2 N = tally (Bit 2 3) (N+1) := by
  unfold Baseline17.count Baseline17.samples tally
  congr 2

theorem winning14 : LowerDensity (Win 1 4) := by
  refine ⟨1008,3,by decide,?_⟩
  intro N hn
  have bound := Baseline17.density14 (N := N-1) (by omega)
  rwa [baseline14,Nat.sub_add_cancel (by omega : 1 ≤ N)] at bound

theorem losing23 : LowerDensity (Bit 2 3) := by
  refine ⟨264384,1,by decide,?_⟩
  intro N hn
  have bound := Baseline17.density23 (N-1)
  rwa [baseline23,Nat.sub_add_cancel hn] at bound

theorem losing14 (hc : PaperBound 1 4 c) : LowerDensity (Bit 1 4) := by
  exact Mirror17.density hc

private theorem sample23 (N : Nat) :
    Sample30.count 17 N = tally (Win 2 3) (N+1) := by
  unfold Sample30.count Sample30.winners tally
  congr 2

theorem winning23 (hc : PaperBound 2 3 c) : LowerDensity (Win 2 3) := by
  let Q := Sample30.gap c
  have pos : 0 < Q := by unfold Q Sample30.gap; omega
  refine ⟨Q*921,2,Nat.mul_pos pos (by decide),?_⟩
  intro N hn
  have init : 0 < tally (Win 2 3) N := by
    have start := Sparse.base_sound (u := 2) (v := 3) (n := 48) (x := 0x6318c6230863)
      (by decide) (by decide) (by decide +kernel)
    have z : Win 2 3 1 := by
      intro bad
      exact (by decide +kernel : ¬ (0x6318c6230863 : Nat).testBit 47 = true)
        ((start 47 (by decide)).mpr bad)
    have member : 1 ∈ (List.range N).filter (fun i => decide (Win 2 3 i)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hn,decide_eq_true z⟩
    exact List.length_pos_of_mem member
  have bound := Sample30.density17 hc (N-1)
  rw [sample23,Nat.sub_add_cancel (by omega : 1 ≤ N)] at bound
  have lt : 36*((N-1)/12)-899 < (9*tally (Win 2 3) N+1)*Q :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le bound)
  have slack := Nat.mul_le_mul_left Q (show 9*tally (Win 2 3) N+1+911 ≤
      921*tally (Win 2 3) N by omega)
  rw [Nat.mul_comm _ Q] at lt
  rw [Nat.mul_add Q _ 911,Nat.mul_comm Q 911] at slack
  rw [Nat.mul_assoc]
  omega

theorem both_positive (g : Rank.Star u v) (hc : PaperBound u v c) :
    LowerDensity (Bit u v) ∧ LowerDensity (Win u v) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨losing14 hc,winning14⟩
  · exact ⟨losing23,winning23 hc⟩

theorem no_uniform (g : Rank.Star u v)
    (thin : ¬ LowerDensity (Bit u v) ∨ ¬ LowerDensity (Win u v)) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  have h := both_positive g hc
  exact thin.elim (fun e => e h.1) (fun e => e h.2)

end IMark.Long.Common17
