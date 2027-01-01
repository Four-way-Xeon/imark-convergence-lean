import IMark.Research.RayWeightMachine
import IMark.Research.RayWeightRoot

/-!
# Consequences of quadratic separation for both starred games

A fixed coding with f(1)≠f(2) needs to be correct only on the two
scores 1 and 2, and only in the column under test. If pointwise
convergence fails, any N-state predictor makes at least N+1 errors
on multiples of five in each sufficiently late interval of length
(29120 b N+1)²+5. The threshold is uniform over all such predictors.
-/

namespace IMark.Long.OffsetGrid.WeightPair

open Rank GrowthWeight Complexity

variable {u v b N K x L n : Nat} {f F : Nat → Nat}

theorem local_count (g : Star u v) (hb : 1 < b) (M : DigitMachine b N F)
    (sep : f 1 ≠ f 2) (pos : 0 < K) (high : limit b K ≤ weight u v x) :
    ∃ a, a%5=x%5 ∧ a+(scale b K)^2 < x ∧
      ∃ errors : List Nat, errors.Nodup ∧ K+1 ≤ errors.length+N ∧
        ∀ m ∈ errors, a < m ∧ m < a+(scale b K)^2 ∧ Error u v x f F m := by
  obtain ⟨a,_,res,far,room⟩ := large g (n := scale b K) (Nat.succ_pos _) high
  obtain ⟨l,unique,many,whereAt⟩ := count g hb M sep pos room
  refine ⟨a,res,by omega,l,unique,many,?_⟩
  intro m mem
  obtain ⟨lo,hi,r,rest⟩ := whereAt m mem
  exact ⟨lo,hi,r.trans res,rest⟩

/-- Correctness on just a partial column below x suffices. -/
theorem column_lt (g : Star u v) (hb : 1 < b) (M : DigitMachine b N F)
    (sep : f 1 ≠ f 2)
    (reads : ∀ m, m < x → m%5=x%5 → value u v m=1 ∨ value u v m=2 →
      F m=f (value u v m)) : weight u v x < limit b N := by
  apply Nat.lt_of_not_ge
  intro high
  have pos : 0 < N := by have := (M.state 0).isLt;omega
  obtain ⟨a,_,endBefore,l,_,many,whereAt⟩ := local_count g hb M sep pos high
  cases l with
  | nil => simp at many;omega
  | cons m l =>
    obtain ⟨_,hi,r,score,wrong⟩ := whereAt m (by simp)
    exact wrong (reads m (by omega) r score)

/-- The weight limit has order (bN)² and applies also to parity or
a single bit recognizing exactly the score one. -/
theorem weight_lt (g : Star u v) (hb : 1 < b) (sep : f 1 ≠ f 2)
    (M : DigitMachine b N (fun m => f (value u v m))) (x : Nat) :
    weight u v x < 400000000*(14560*b*N+1)^2 :=
  column_lt g hb M sep (fun _ _ _ _ => rfl)

private theorem room_after (g : Star u v) (hn : 0 < n)
    (high : 400000000*n^2 ≤ weight u v (x+650000000*n^2)) : Large u v x n := by
  have sq := Nat.pow_pos (n := 2) hn
  let r := 130000000*n^2
  have z := zone_of_weight g (x := x+650000000*n^2) (r := r) (by unfold r;omega)
  rw [show x+650000000*n^2-5*r=x by unfold r;omega] at z
  exact fun m lo cap rem => z.sub (by unfold r;omega) (by unfold r;omega) rem

/-- An explicit window size, simultaneous over the predictor and its
interpretation. The onset is controlled by the last losing multiple L. -/
theorem errors_after (g : Star u v) (last : LastCenter u v L) (hb : 1 < b)
    (M : DigitMachine b N F) (sep : f 1 ≠ f 2) (pos : 0 < K)
    (late : (2*limit b K+1)*L ≤ x) :
    ∃ errors : List Nat, errors.Nodup ∧ K+1 ≤ errors.length+N ∧
      ∀ m ∈ errors, x < m ∧ m ≤ x+(scale b K)^2+5 ∧ 5 ∣ m ∧
        (value u v m=1 ∨ value u v m=2) ∧ F m ≠ f (value u v m) := by
  let a := x+(5-x%5)
  let y := a+650000000*(scale b K)^2
  have base : 5 ∣ a := by unfold a;omega
  have hit : 5 ∣ y := by unfold y;omega
  have high : limit b K ≤ weight u v y := by
    have bound := tail_lower last.size last.last hit
    apply Nat.le_of_not_gt
    intro low
    have strict := Nat.mul_lt_mul_of_pos_right (show 2*weight u v y+1 < 2*limit b K+1
      by omega) (show 0 < L by have := last.size;omega)
    have : x ≤ y := by unfold y a;omega
    omega
  have room := room_after (x := a) (n := scale b K) g (Nat.succ_pos _) high
  obtain ⟨l,unique,many,whereAt⟩ := count g hb M sep pos room
  refine ⟨l,unique,many,?_⟩
  intro m mem
  obtain ⟨lo,hi,r,rest⟩ := whereAt m mem
  have : x ≤ a ∧ a ≤ x+5 := by unfold a;omega
  exact ⟨by omega,by omega,by omega,rest⟩

theorem frequent (g : Star u v) (fail : ¬ Pointwise u v) (hb : 1 < b) (N : Nat) :
    ∃ A, ∀ F f : Nat → Nat, DigitMachine b N F → f 1 ≠ f 2 →
      ∀ x, A ≤ x → ∃ errors : List Nat, errors.Nodup ∧ N+1 ≤ errors.length ∧
        ∀ m ∈ errors, x < m ∧ m ≤ x+(29120*b*N+1)^2+5 ∧ 5 ∣ m ∧
          (value u v m=1 ∨ value u v m=2) ∧ F m ≠ f (value u v m) := by
  obtain ⟨L,last⟩ := (lastCenter_iff g).mpr fail
  refine ⟨(2*limit b (2*N)+1)*L,?_⟩
  intro F f M sep x late
  obtain ⟨l,unique,many,wrong⟩ := errors_after g last hb M sep
    (by have := (M.state 0).isLt;omega : 0 < 2*N) late
  have eq : scale b (2*N)=29120*b*N+1 := by
    unfold scale
    rw [show 29120=14560*2 by decide]
    congr 1
    ac_rfl
  rw [eq] at wrong
  exact ⟨l,unique,by omega,wrong⟩

end IMark.Long.OffsetGrid.WeightPair
