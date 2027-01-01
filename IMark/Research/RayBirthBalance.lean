import IMark.Research.RayBirthCount

/-!
# Conservation along odd ternary rays

A mark at x has a single prospective child at 3x+4. A missing child
is exactly a loss at 3x+3. Accounting for the matched pairs gives an
identity for every cutoff, before any eventual regime is assumed.
-/

namespace IMark.Long.Rank.Phase14.Exit

open IMark.Ternary IMark.Long.Tracks

def Marked (x : Nat) := x%10=3 ∧ Z x

def Stop (x : Nat) := Marked x ∧ ¬ Z (3*x+4)

instance : DecidablePred Marked := fun _ => by unfold Marked Z; infer_instance
instance : DecidablePred Stop := fun _ => by unfold Stop Z; infer_instance

variable {P x y N M : Nat}

theorem stop_iff : Stop x ↔ Marked x ∧ Bad (3*x+3) := by
  unfold Stop
  refine and_congr_right (fun q => ?_)
  have odd := q.1
  have child := q.2
  have h : ¬Z (3*x) := fun z => quotient_ne (Or.inr rfl) (by omega) z child
  constructor
  · intro no
    have hit : Z (3*x+3) := by
      apply Classical.byContradiction
      intro nz
      have g := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
        (m := 3*x+4) (by omega) no (by simpa using h)
        (by rwa [show 3*x+4-1=3*x+3 by omega])
      have := gate_dvd g
      omega
    exact ⟨hit,by omega⟩
  intro hit
  exact add_u_ne (by decide : 0 < 1) hit.1

theorem Clear.stop_bound (h : Clear P) (q : Stop x) : 3*x+3 ≤ P :=
  Nat.le_of_not_gt fun lt => h _ lt (stop_iff.mp q).2

theorem child_rise (x : Nat) :
    Rise (3*x+4) ↔ Marked (3*x+4) ∧ ¬Marked x := by
  rw [Rise,Marked,Marked,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have odd : (3*x+4)%10=3 ↔ x%10=3 := by omega
  have d : 3 ∣ 3*x := Nat.dvd_mul_right _ _
  by_cases a : x%10=3 <;> simp [odd,a,d]

private theorem single {x : Nat} (no : ¬3 ∣ x-4) : Rise x ↔ Marked x := by
  simp [Rise,Marked,no]

private theorem step (Q : Nat → Prop) [DecidablePred Q] (n : Nat) :
    tally Q (n+1) = tally Q n + if Q n then 1 else 0 := by
  simp [tally,List.range_succ,List.filter_append]
  split <;> simp_all

private theorem at_child (n : Nat) :
    (if Rise (3*n+4) then 1 else 0) + (if Marked n then 1 else 0) =
    (if Stop n then 1 else 0) + (if Marked (3*n+4) then 1 else 0) := by
  have link : Stop n ↔ Marked n ∧ ¬Marked (3*n+4) := by
    unfold Stop Marked
    by_cases a : n%10=3
    · simp [a,show (3*n+4)%10=3 by omega]
    simp [a]
  by_cases a : Marked n <;> by_cases b : Marked (3*n+4) <;>
    simp [child_rise,link,a,b]

/-- Starts below 3N+4 minus stops below N count exactly the marks
in [N,3N+4). The additive form avoids truncated subtraction. -/
theorem balance (N : Nat) :
    tally Rise (3*N+4) + tally Marked N =
    tally Stop N + tally Marked (3*N+4) := by
  induction N with
  | zero => decide +kernel
  | succ N ih =>
    have a : Rise (3*N+4+1) ↔ Marked (3*N+4+1) := single (by omega)
    have b : Rise (3*N+4+1+1) ↔ Marked (3*N+4+1+1) := single (by omega)
    have c := at_child N
    rw [show 3*N.succ+4=3*N+4+1+1+1 by omega,step Rise,step Rise,step Rise,
      step Marked N,step Stop,step Marked,step Marked,step Marked]
    have a' : (if Rise (3*N+4+1) then 1 else 0) =
        (if Marked (3*N+4+1) then 1 else 0) := by simp [a]
    have b' : (if Rise (3*N+4+1+1) then 1 else 0) =
        (if Marked (3*N+4+1+1) then 1 else 0) := by simp [b]
    rw [a',b']
    clear a b a' b'
    simp only [show 3*N+4+1+1=3*N+6 by omega,show 3*N+4+1=3*N+5 by omega]
    omega

private theorem monotone (Q : Nat → Prop) [DecidablePred Q] (le : N ≤ M) :
    tally Q N ≤ tally Q M := by
  induction M with
  | zero => rw [show N=0 by omega]; exact Nat.le_refl _
  | succ M ih =>
    by_cases l : N ≤ M
    · rw [step]
      exact Nat.le_trans (ih l) (Nat.le_add_right _ _)
    rw [show N=M+1 by omega]
    exact Nat.le_refl _

theorem stops_le (N : Nat) : tally Stop N ≤ tally Rise (3*N+4) := by
  have := balance N
  have := monotone Marked (by omega : N ≤ 3*N+4)
  omega

end IMark.Long.Rank.Phase14.Exit
