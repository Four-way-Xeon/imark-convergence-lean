import IMark.Research.GrowthPairs

/-!
# Frequencies of the true numerical values under pointwise failure

Both starred games would have the same frequencies:

* value 0 has frequency 24/60,
* value 1 has frequency 19/60,
* value 2 has frequency 17/60,
* every larger value has frequency zero.

The quadratic logarithmic discrepancy estimate is uniform over all block
locations and all values. It is conditional on failure of pointwise
convergence, which is stronger than failure of a common settling time.
-/

namespace IMark.Long.GrowthFrequency

open Density GrowthCloud GrowthCost GrowthPairs
open Rank (Star Pointwise)

variable {u v j k A B N C : Nat} {f : Nat → Nat}

/-- Frequency numerator with a common denominator of 60. -/
def rate (j : Nat) := if j = 0 then 24 else if j = 1 then 19 else if j = 2 then 17 else 0

theorem rate_le (j : Nat) : rate j ≤ 24 := by
  unfold rate
  split <;> (try split) <;> (try split) <;> omega

private theorem expected_count (A j : Nat) (size : N ≤ 2^k) :
    12*total (expected j) (A+1) N ≤ rate j*N+20*(k+1)^2 ∧
    rate j*N ≤ 12*total (expected j) (A+1) N+20*(k+1)^2 := by
  have parity := GrowthParity.interval A size
  by_cases e : j = 0
  · subst j
    rw [show expected 0 = fun _ => 2 by rfl,const,show rate 0 = 24 by rfl]
    omega
  by_cases i : j = 1
  · subst j
    rw [show expected 1 = fun n => 1 + GrowthParity.even n by rfl,add,const,
      show rate 1 = 19 by rfl]
    omega
  by_cases t : j = 2
  · subst j
    have both : (fun m => expected 2 m + GrowthParity.even m) = fun _ => 2 := by
      funext m
      change 2-GrowthParity.even m+GrowthParity.even m = 2
      have := even_le m
      omega
    have eq := add (expected 2) GrowthParity.even (A+1) N
    rw [both,const] at eq
    rw [show rate 2 = 17 by rfl]
    omega
  rw [show expected j = fun _ => 0 by funext m; simp [expected,e,i,t],const,
    show rate j = 0 by simp [rate,e,i,t]]
  omega

/-- Both the parity discrepancy and the true numerical count error
have quadratic logarithmic order after pairing. -/
theorem aligned (g : Star u v) (prices : Budget u v C)
    (size : N ≤ 2^k) (A j : Nat) :
    let X := total (occurs u v j) (5*(A+1)) (5*N)
    60*X ≤ rate j*(5*N)+(60*(8*(60*C+35))+100)*(k+1)^2 ∧
    rate j*(5*N) ≤ 60*X+(60*(8*(60*C+35))+100)*(k+1)^2 := by
  dsimp only
  have out := prices.interval g size A j
  unfold Close at out
  rw [actual_total] at out
  have expect := expected_count A j size
  rw [Nat.add_mul,Nat.mul_assoc 60 (8*(60*C+35)),Nat.mul_left_comm (rate j) 5]
  omega

private theorem move (cap : ∀ a, f a ≤ 1) (A N t : Nat) :
    total f A N ≤ total f (A+t) N+t ∧ total f (A+t) N ≤ total f A N+t := by
  have eq := total_add f A N t
  rw [Nat.add_comm N t,total_add] at eq
  have lo : total f A t ≤ t*1 := upper fun _ _ _ => cap _
  have hi : total f (A+N) t ≤ t*1 := upper fun _ _ _ => cap _
  omega

private theorem round (cap : ∀ a, f a ≤ 1) (A N : Nat) :
    total f A N ≤ total f (5*(A/5+1)) (5*(N/5))+9 ∧
    total f (5*(A/5+1)) (5*(N/5)) ≤ total f A N+9 := by
  have shifted := move cap A (5*(N/5)) (5*(A/5+1)-A)
  rw [Nat.add_sub_of_le (by omega : A ≤ 5*(A/5+1))] at shifted
  have eq := total_add f A (5*(N/5)) (N%5)
  rw [Nat.div_add_mod] at eq
  have low : total f (A+5*(N/5)) (N%5) ≤ N%5*1 := upper fun _ _ _ => cap _
  omega

/-- Uniform discrepancy with one constant for every output, every
start A and every block length up to 2^k. -/
def Quadratic (u v : Nat) := ∃ C : Nat, ∀ k A N j : Nat, N ≤ 2^k →
  60*total (occurs u v j) A N ≤ rate j*N+C*(k+1)^2 ∧
  rate j*N ≤ 60*total (occurs u v j) A N+C*(k+1)^2

theorem discrepancy (g : Star u v) (fail : ¬ Pointwise u v) : Quadratic u v := by
  obtain ⟨C,prices⟩ := budget g fail
  refine ⟨60*(8*(60*C+35))+100+640,?_⟩
  intro k A N j size
  have le : N/5 ≤ 2^k := by omega
  have high := aligned g prices le (A/5) j
  dsimp only at high
  have diff := round (occurs_le u v j) A N
  have bound := Nat.mul_le_mul (rate_le j) (show N%5 ≤ 4 by omega)
  have eq : rate j*N = rate j*(5*(N/5))+rate j*(N%5) := by rw [← Nat.mul_add,Nat.div_add_mod]
  have pp : 0 < (k+1)^2 := Nat.pow_pos (by omega)
  rw [Nat.add_mul (60*(8*(60*C+35))+100)]
  omega

/-- Uniform convergence of empirical frequencies with denominator 60.
The tolerance in each frequency is 1/(60q), with one length cutoff
valid simultaneously for all locations and all output symbols. -/
def Frequencies (u v : Nat) := ∀ q : Nat, 0 < q → ∃ M : Nat, ∀ A N j : Nat, M ≤ N →
  q*(60*total (occurs u v j) A N) ≤ q*(rate j*N)+N ∧
  q*(rate j*N) ≤ q*(60*total (occurs u v j) A N)+N

private theorem cube (k : Nat) : (k+2)^3 ≤ 10000*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases small : k < 5
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
        rfl|rfl|rfl|rfl|rfl <;> decide
    have step := Nat.pow_le_pow_left (show 7*(k+1+2) ≤ 8*(k+2) by omega) 3
    rw [Nat.mul_pow,Nat.mul_pow] at step
    rw [Nat.pow_succ 2 k]
    omega

private theorem bracket (hn : 0 < N) : ∃ k, 2^k ≤ N ∧ N ≤ 2^(k+1) := by
  suffices aux : ∀ j, N ≤ 2^j → ∃ k, 2^k ≤ N ∧ N ≤ 2^(k+1) from
    aux N (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  intro j
  induction j with
  | zero => intro h; exact ⟨0,by simp; omega,by rw [Nat.pow_zero] at h; omega⟩
  | succ j ih =>
    intro h
    by_cases le : N ≤ 2^j
    · exact ih le
    exact ⟨j,by omega,h⟩

private theorem shrink (r : Nat) (large : 2^(10000*r) ≤ N) :
    ∃ k, N ≤ 2^k ∧ r*(k+1)^2 ≤ N := by
  have hN := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) large
  obtain ⟨k,lo,hi⟩ := bracket hN
  have lower := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans large hi)
  have e := Nat.mul_le_mul_right ((k+2)^2) (show 10000*r ≤ k+2 by omega)
  have bound := cube k
  rw [Nat.mul_assoc,Nat.mul_comm (k+2),← Nat.pow_succ] at e
  change 10000*(r*(k+2)^2) ≤ (k+2)^3 at e
  exact ⟨k+1,hi,by change r*(k+2)^2 ≤ N; omega⟩

theorem Quadratic.frequencies (h : Quadratic u v) : Frequencies u v := by
  obtain ⟨C,estimate⟩ := h
  intro q _
  refine ⟨2^(10000*(q*C)),?_⟩
  intro A N j large
  obtain ⟨k,size,small⟩ := shrink (q*C) large
  obtain ⟨a,b⟩ := estimate k A N j size
  have left := Nat.mul_le_mul_left q a
  have right := Nat.mul_le_mul_left q b
  rw [Nat.mul_add,← Nat.mul_assoc q C] at left right
  exact ⟨Nat.le_trans left (Nat.add_le_add_left small _),
    Nat.le_trans right (Nat.add_le_add_left small _)⟩

theorem frequencies (g : Star u v) (fail : ¬ Pointwise u v) : Frequencies u v :=
  (discrepancy g fail).frequencies

/-- A violation of these numerical frequencies would prove pointwise
convergence without first exhibiting an infinite set of losing centres. -/
theorem pointwise_of_wrong_frequency (g : Star u v) (h : ¬ Frequencies u v) :
    Pointwise u v := Classical.byContradiction fun fail => h (frequencies g fail)

private theorem extreme_block (g : Star u v) {n : Nat} (pos : 0 < n)
    (outer : j = 0 ∨ 4 ≤ j) : Close (12*actual u v j n) (rate j) (60*cost u v n) := by
  by_cases z : cost u v n = 0
  · have nz : value u v (5*n) ≠ 0 := by
      intro e
      have h := (ordinary (t := 5*n) z (by omega) (by omega)).1.mp e
      unfold Matching.Ideal at h
      unfold Star at g
      omega
    have small : value u v (5*n) ≤ 3 := by
      by_cases high : GrowthHigh.high u v n = 1
      · have := (GrowthHigh.descend g pos z high).2.1
        omega
      have low := GrowthHigh.high_le u v n
      have := GrowthHigh.high_zero.mp (show GrowthHigh.high u v n = 0 by omega)
      omega
    rw [actual_good g pos z]
    unfold Close histogram rate
    grind
  have cap : actual u v j n ≤ 5*1 := upper fun _ _ _ => occurs_le _ _ _ _
  have := rate_le j
  unfold Close
  omega

private theorem extreme_aligned (g : Star u v) (outer : j = 0 ∨ 4 ≤ j) (A N : Nat) :
    Close (60*total (occurs u v j) (5*(A+1)) (5*N)) (rate j*(5*N))
      (300*total (cost u v) (A+1) N) := by
  rw [← actual_total]
  induction N generalizing A with
  | zero => simp [Close,total]
  | succ N ih =>
    have block := extreme_block g (n := A+1) (by omega) outer
    have rest := ih (A+1)
    unfold Close at *
    rw [total,total,Nat.mul_succ,Nat.mul_add (rate j)]
    omega

/-- The two outer output classes satisfy the stronger logarithmic
bound. In particular the value 4 occurs at most O(log N) times in
every interval of length N. -/
theorem extremes (g : Star u v) (fail : ¬ Pointwise u v) :
    ∃ C : Nat, ∀ k A N j : Nat, N ≤ 2^k → (j = 0 ∨ 4 ≤ j) →
      60*total (occurs u v j) A N ≤ rate j*N+C*(k+1) ∧
      rate j*N ≤ 60*total (occurs u v j) A N+C*(k+1) := by
  obtain ⟨C,prices⟩ := local_cost g fail
  refine ⟨300*C+640,?_⟩
  intro k A N j size outer
  have ps := prices k (N/5) (by omega) (A/5)
  have exact := extreme_aligned g outer (A/5) (N/5)
  unfold Close at exact
  have diff := round (occurs_le u v j) A N
  have bound := Nat.mul_le_mul (rate_le j) (show N%5 ≤ 4 by omega)
  have eq : rate j*N = rate j*(5*(N/5))+rate j*(N%5) := by rw [← Nat.mul_add,Nat.div_add_mod]
  rw [Nat.add_mul,Nat.mul_assoc 300]
  omega

def large (u v n : Nat) := if 3 ≤ value u v n then 1 else 0

private theorem partition (u v A N : Nat) :
    total (occurs u v 0) A N + total (occurs u v 1) A N +
    total (occurs u v 2) A N + total (large u v) A N = N := by
  have eq : (fun n => occurs u v 0 n+occurs u v 1 n+occurs u v 2 n+large u v n) =
      (fun _ => 1) := by
    funext n
    unfold occurs large
    grind
  rw [← add,← add,← add,eq,const,Nat.mul_one]

/-- A single bound on the total number of outputs at least 3,
with no restriction on which larger values are counted. -/
theorem combined (g : Star u v) (fail : ¬ Pointwise u v) :
    ∃ C : Nat, ∀ k A N : Nat, N ≤ 2^k → total (large u v) A N ≤ C*(k+1)^2 := by
  obtain ⟨C,h⟩ := discrepancy g fail
  refine ⟨C,?_⟩
  intro k A N size
  have a := (h k A N 0 size).2
  have b := (h k A N 1 size).2
  have c := (h k A N 2 size).2
  rw [show rate 0 = 24 by rfl] at a
  rw [show rate 1 = 19 by rfl] at b
  rw [show rate 2 = 17 by rfl] at c
  have := partition u v A N
  omega

end IMark.Long.GrowthFrequency
