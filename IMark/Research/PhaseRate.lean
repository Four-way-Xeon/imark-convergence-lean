import IMark.Research.PhaseOverlap

/-!
# Transfer of sublinear growth bounds

For a prescribed growth function H, compare the number of missing
zeros in sliding five-heap windows with the number of individual
outcomes differing from the ordinary residues. The result holds
for prefixes and also for estimates uniform over all intervals.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity GrowthCloud

variable {u v s A N C d : Nat} {H f : Nat → Nat}

/-- Uniform contraction after normalizing by length. -/
def Discount (H : Nat → Nat) (s : Nat) :=
  1 ≤ s ∧ ∀ d, d=2 ∨ d=3 → ∀ n, (s+1)*H (d*n) ≤ s*(d*H n)

def Prefix (f H : Nat → Nat) := ∃ C, ∀ n, total f 0 n ≤ C*H n
def Uniform (f H : Nat → Nat) := ∃ C, ∀ a n, total f a n ≤ C*H n

private theorem shift (f : Nat → Nat) (a n i : Nat) :
    total (fun x => f (x+i)) a n = total f (a+i) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [total,ih,total.eq_2 f,show a+1+i=a+i+1 by omega]

private theorem windows {w : Nat} (f : Nat → Nat)
    (lim : ∀ i, i < w → total f (A+i) N ≤ C) :
    total (fun x => total f x w) A N ≤ w*C := by
  have roll (x : Nat) : total f x w = total (fun i => f (x+i)) 0 w := by
    have e := shift f 0 w x
    simpa only [Nat.zero_add,Nat.add_comm x] using e.symm
  simp only [roll]
  rw [swap (fun i x => f (x+i))]
  apply upper
  intro i _ hi
  rw [shift]
  exact lim i (by omega)

private theorem from_prefix {w : Nat} (cap : ∀ n, f n ≤ 2)
    (budget : ∀ m, total f 0 m ≤ C*H m) (positive : ∀ n, 1 ≤ H n) :
    total (fun x => total f x w) A N ≤ w*((C+2*w)*H (A+N)) := by
  apply windows
  intro i hi
  have left := within f (A := 0) (a := A+i) (n := N)
    (N := A+N+i) (by omega) (by omega)
  rw [total_add f 0 (A+N)] at left
  have edge := upper (A := 0+(A+N)) (N := i) (fun n _ _ => cap n)
  have high := budget (A+N)
  have spare := Nat.le_mul_of_pos_right (2*w) (positive (A+N))
  rw [Nat.add_mul]
  omega

private theorem discount_mul (h : Discount H s) (C n : Nat) (hd : d=2 ∨ d=3) :
    (s+1)*(C*H (d*n)) ≤ s*(d*(C*H n)) := by
  rw [Nat.mul_left_comm (s+1) C, Nat.mul_left_comm d C, Nat.mul_left_comm s C]
  exact Nat.mul_le_mul_left C (h.2 d hd n)

/-- A coefficient independent of the lightest scale and of the interval origin. -/
theorem uniform_bound (g : Star u v) (h : Discount H s)
    (lim : ∀ a n, total (deficit u v) a n ≤ C*H n) (A N : Nat) :
    total (mismatch u v) A N ≤ (6*s+4)*12*C*H N := by
  have b : Budget u v s (fun _ n => (12*C)*H n) := by
    constructor
    · intro a n
      rw [Nat.mul_assoc]
      exact windows _ (fun i _ => lim (a+i) n)
    intro d hd a n
    exact discount_mul h _ _ hd
  simpa only [Nat.mul_assoc] using mismatch_bound g b A N

/-- For a prefix bound, absorb the rightmost incomplete test windows. -/
theorem prefix_bound (g : Star u v) (h : Discount H s) (positive : ∀ n, 1 ≤ H n)
    (lim : ∀ n, total (deficit u v) 0 n ≤ C*H n) (N : Nat) :
    total (mismatch u v) 0 N ≤ (6*s+4)*12*(C+24)*H N := by
  have b : Budget u v s (fun a n => 12*(C+24)*H (a+n)) := by
    constructor
    · intro a n
      rw [Nat.mul_assoc]
      exact from_prefix (w := 12) (fun n => by unfold deficit;omega) lim positive
    intro d hd a n
    rw [← Nat.mul_add d a n]
    exact discount_mul h _ _ hd
  have z := mismatch_bound g b 0 N
  rw [Nat.zero_add] at z
  simpa only [Nat.mul_assoc] using z

private def normal (u v x : Nat) := if x%5=u ∨ x%5=v then 1 else 0

private theorem standard (g : Star u v) (n : Nat) : total (normal u v) n 5 = 2 := by
  have hf : ∀ i : Fin 5, total (normal u v) i.val 5 = 2 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have eq (i : Nat) : normal u v (n+i) = normal u v (n%5+i) := by
    unfold normal
    rw [Nat.add_mod n i,Nat.add_mod (n%5) i,Nat.mod_mod]
  have f := hf ⟨n%5,by omega⟩
  change total (normal u v) (n%5) 5 = 2 at f
  simpa only [total,Nat.add_assoc,eq 1,eq 2,eq 3,eq 4,
    show normal u v n = normal u v (n%5) from eq 0] using f

theorem reverse (g : Star u v) (n : Nat) :
    deficit u v n ≤ total (mismatch u v) n 5 := by
  have pay (i : Nat) : normal u v i ≤ mark u v i + mismatch u v i := by
    unfold normal mark mismatch Matching.Ideal
    split <;> split <;> split <;> grind
  have sum := mono (A := n) (N := 5) (fun i _ _ => pay i)
  rw [standard g n,add] at sum
  unfold deficit window count
  omega

theorem uniform_iff (g : Star u v) (h : Discount H s) :
    Uniform (deficit u v) H ↔ Uniform (mismatch u v) H := by
  constructor
  · rintro ⟨C,lim⟩
    exact ⟨_,uniform_bound g h lim⟩
  rintro ⟨C,lim⟩
  refine ⟨5*C,fun a n => Nat.le_trans (mono (fun i _ _ => reverse g i)) ?_⟩
  rw [Nat.mul_assoc]
  exact windows _ (fun i _ => lim (a+i) n)

theorem prefix_iff (g : Star u v) (h : Discount H s) (positive : ∀ n, 1 ≤ H n) :
    Prefix (deficit u v) H ↔ Prefix (mismatch u v) H := by
  constructor
  · rintro ⟨C,lim⟩
    exact ⟨_,prefix_bound g h positive lim⟩
  rintro ⟨C,lim⟩
  refine ⟨5*(C+10),fun n => Nat.le_trans (mono (fun i _ _ => reverse g i)) ?_⟩
  rw [Nat.mul_assoc]
  simpa only [Nat.zero_add] using from_prefix (A := 0) (N := n) (w := 5)
    (fun i => by unfold mismatch;split <;> omega) lim positive

end IMark.Long.PhaseAverage
