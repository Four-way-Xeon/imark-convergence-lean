import IMark.Research.CrossCue23
import IMark.Research.CrossGrid

/-!
# One common binary sequence detects pointwise convergence in each game

At t=90*k the first output reads six bits. The second reads
sixteen other bits. All are from the same sequence, equal to true
exactly at heaps where both games are winning. Each individual
output occurs arbitrarily late if and only if the corresponding
game converges pointwise. No bound for the convergence time
independent of the starting heap is assumed or inferred here.
-/

namespace IMark.Long.Cross

open Rank Train

variable {b k m u v : Nat}

def Cue14 (k : Nat) :=
  Signal 1 4 (90*k) ∨ Signal 1 4 (90*k+30) ∨ Signal 1 4 (90*k+60)

def cue (u k : Nat) := if u = 1 then Cue14 k else Cue23 k

instance : DecidablePred Win := fun _ => by unfold Win; infer_instance

def common (x : Nat) := decide (Win x)

def read14 (w : Nat → Bool) (t : Nat) :=
  w (t+1) || w (t+4) || w (t+31) || w (t+34) || w (t+61) || w (t+64)

def read23 (w : Nat → Bool) (t : Nat) :=
  (!w t && !w (t+10) && !(w (t-4) && w (t-1)) && !(w (t+9) && w (t+11))) ||
  w (t+17) || w (t+18) || w (t+37) || w (t+38) || w (t+52) || w (t+53) ||
  w (t+67) || w (t+68) || w (t+82) || w (t+83)

def read (u : Nat) (w : Nat → Bool) (k : Nat) :=
  if u = 1 then read14 w (90*k) else read23 w (90*k)

private theorem choose14 (z : value 1 4 (30*m) = 0) : Cue14 (m/3) := by
  have win : Signal 1 4 (30*m) :=
    signal_on (.inl ⟨rfl,rfl⟩) (Tracks.add_u_ne (by decide) z) (Tracks.add_v_ne (by decide) z)
  rcases (by omega : 30*m = 90*(m/3) ∨ 30*m = 90*(m/3)+30 ∨
      30*m = 90*(m/3)+60) with e|e|e
  · exact .inl (by rwa [← e])
  · exact .inr (.inl (by rwa [← e]))
  exact .inr (.inr (by rwa [← e]))

private theorem no_sample (h : Phase14.Tail.Law b) (hm : b ≤ m) : ¬ Signal 1 4 (30*m) := by
  apply signal_off (.inl ⟨rfl,rfl⟩)
  · rw [show 30*m+1=5*(6*m)+1 by omega]
    apply (h.right_rule _ (by omega)).mpr
    rintro ⟨even,_⟩
    omega
  rw [show 30*m+4=5*(6*m+1)-1 by omega]
  apply (h.left_rule _ (by omega)).mpr
  exact ⟨fun e => by have := ((h.triple _ (by omega)).mp e).1; omega,
    fun e => by have := ((h.triple _ (by omega)).mp e).1; omega⟩

theorem no_cue14 (h : Phase14.Tail.Law b) (hk : b ≤ k) : ¬ Cue14 k := by
  rintro (e|e|e)
  · exact no_sample h (m := 3*k) (by omega) (by rwa [show 30*(3*k)=90*k by omega])
  · exact no_sample h (m := 3*k+1) (by omega) (by rwa [show 30*(3*k+1)=90*k+30 by omega])
  exact no_sample h (m := 3*k+2) (by omega) (by rwa [show 30*(3*k+2)=90*k+60 by omega])

private theorem columns23 (k : Nat) :
    Cue23 k ↔ Bridge (90*k) ∨ Joint 2 3 (18*k+3) ∨ Joint 2 3 (18*k+7) ∨
      Joint 2 3 (18*k+10) ∨ Joint 2 3 (18*k+13) ∨ Joint 2 3 (18*k+16) := by
  simp only [Cue23,Regular,or_and_right,exists_or,exists_eq_left]

theorem read_correct (g : Star u v) (k : Nat) : read u common k = true ↔ cue u k := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change read14 common (90*k) = true ↔ Cue14 k
    simp [read14,common,Cue14,Signal,Nat.add_assoc,or_assoc]
  change read23 common (90*k) = true ↔ Cue23 k
  rw [columns23]
  simp [read23,common,Bridge,Joint,Signal,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,or_assoc]
  grind

theorem cue_interior (g : Star u v) (pw : Pointwise u v) :
    IMark.Ternary.Interior (cue u) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have full : IMark.GrowthScale.Interior 3 (fun n => value 1 4 (30*n) = 0) :=
      thirty_interior (.inl ⟨rfl,rfl⟩) pw
    apply full.near (N := 0) (D := 3) (E := 2) (by decide)
    exact fun n _ z => ⟨3,n/3,by omega,by omega,choose14 z,by omega⟩
  have full : IMark.GrowthScale.Interior 3 (Triple 2 3) :=
    triple_interior (.inr ⟨rfl,rfl⟩) pw
  apply full.near (N := 1) (D := 18) (E := 17) (by decide)
  exact fun n hn z => ⟨18,n/18,by omega,by omega,cue23_of_triple hn z,by omega⟩

theorem cue_iff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ k, N ≤ k ∧ cue u k := by
  refine ⟨fun p => visits_late (cue_interior g p),?_⟩
  intro often
  apply Classical.byContradiction
  intro fail
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨b,h⟩ := Phase14.Tail.failure_iff.mp fail
    obtain ⟨k,hk,p⟩ := often b
    exact no_cue14 h hk p
  obtain ⟨b,h⟩ := Phase23.failure_iff_rays.mp fail
  obtain ⟨k,hk,p⟩ := often (2*b)
  exact no_cue23 h hk p

theorem common_iff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ k, N ≤ k ∧ read u common k = true := by
  simp only [read_correct g,cue_iff g]

theorem common_interior_iff (g : Star u v) :
    Pointwise u v ↔ IMark.Ternary.Interior (fun k => read u common k = true) := by
  simp only [read_correct g]
  exact ⟨cue_interior g,fun full => (cue_iff g).mpr (visits_late full)⟩

end IMark.Long.Cross
