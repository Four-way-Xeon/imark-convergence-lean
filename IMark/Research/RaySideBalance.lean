import IMark.Research.RaySideFour
import IMark.Research.Transfer14Deficit
import IMark.Research.GrowthCloud

/-!
# Exact balance between zeros and fours in the first sparse tail

Each missing zero in a late five-cell block is counted by a four
at one of two scales. The count of fours in every moving interval
[x, 3x+24) is constant and equals the number of surviving seeds.
-/

namespace IMark.Long.Rank.Phase14.Tail

open Density

variable {n x y b k w : Nat}

def fourMark (x : Nat) := if value 1 4 x=4 then 1 else 0
def fours (x len : Nat) := total fourMark x len

theorem Law.four_isolated (h : Law b) (size : 12000*b ≤ x)
    (off : ∀ y, x < y → y ≤ x+w → y%10 ≠ 8) : total fourMark x (w+1)=fourMark x := by
  have none : total fourMark (x+1) w ≤ w*0 := by
    apply GrowthCloud.upper
    intro y lo hi
    have no : value 1 4 y ≠ 4 :=
      fun hi' => off y lo (by omega) ((h.four (by omega)).mp hi').1
    simp [fourMark,no]
  rw [total]
  omega

theorem Law.ten_tile (h : Law b) (size : 2500*b ≤ n) :
    total fourMark (10*n-12) 10 = hit n := by
  have := h.pos
  rw [h.four_isolated (w := 9) (by omega) (by intros;omega)]
  simp only [fourMark,h.four (x := 10*n-12) (by omega),show (10*n-12+12)/10=n by omega,
    show (10*n-12)%10=8 by omega,true_and,event,hit,mark]

theorem Law.five_tile (h : Law b) (size : 2500*b ≤ n) :
    total fourMark (5*n-7) 5 = echoHit n := by
  have := h.pos
  rw [h.four_isolated (w := 4) (by omega) (by intros;omega)]
  by_cases dv : 2 ∣ n+1
  · simp only [fourMark,h.four (x := 5*n-7) (by omega),show (5*n-7+12)/10=(n+1)/2 by omega,
      show (5*n-7)%10=8 by omega,true_and,event,echoHit,dv,↓reduceIte,hit,mark]
  simp only [fourMark,h.four (x := 5*n-7) (by omega),show (5*n-7)%10≠8 by omega,
    false_and,echoHit,dv,↓reduceIte]

theorem Law.ten_count (h : Law b) (size : 2500*b ≤ n) (k : Nat) :
    fours (10*n-12) (10*k)=total hit n k := by
  unfold fours
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have := h.pos
    rw [Nat.mul_succ,Nat.add_comm (10*k),total_add,h.ten_tile size,
      show 10*n-12+10=10*(n+1)-12 by omega,ih (by omega),total]

theorem Law.five_count (h : Law b) (size : 2500*b ≤ n) (k : Nat) :
    fours (5*n-7) (5*k)=total echoHit n k := by
  unfold fours
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have := h.pos
    rw [Nat.mul_succ,Nat.add_comm (5*k),total_add,h.five_tile size,
      show 5*n-7+5=5*(n+1)-7 by omega,ih (by omega),total]

theorem Law.balance (h : Law b) (size : 2500*b ≤ n) (k : Nat) :
    count 1 4 (5*n-1) (5*k) + fours (10*n-12) (10*k) + fours (5*n-7) (5*k) = 2*k := by
  have combine (x t : Nat) : total deficit x t=total hit x t+total echoHit x t := by
    induction t generalizing x with
    | zero => rfl
    | succ t ih => simp only [total,deficit,ih];omega
  rw [h.ten_count size,h.five_count size,Nat.add_assoc,← combine]
  exact h.interval_count (by omega) _

private theorem triple_tile (h : Law b) (size : 12000*b ≤ x) :
    total fourMark (3*x+24) 3=fourMark x := by
  have a : value 1 4 (3*x+24+1) ≠ 4 := fun hit => by
    have := six_of_four (by omega) hit
    omega
  have d : value 1 4 (3*x+24+1+1) ≠ 4 := fun hit => by
    have := six_of_four (by omega) hit
    omega
  simp [total,fourMark,a,d,h.four_triple size]

private theorem move (h : Law b) (size : 12000*b ≤ x) :
    fours (x+1) (2*(x+1)+24)=fours x (2*x+24) := by
  unfold fours
  rw [show 2*(x+1)+24=2*x+23+3 by omega,total_add,show x+1+(2*x+23)=3*x+24 by omega,
    triple_tile h size,show 2*x+24=2*x+23+1 by omega,total.eq_2 _ x,Nat.add_comm]

theorem Law.four_count (h : Law b) (size : 12000*b ≤ x) :
    fours x (2*x+24)=Tail.seeds b := by
  have same (k : Nat) : fours (x+k) (2*(x+k)+24)=fours x (2*x+24) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc,move h (by omega),ih]
  have := h.pos
  have eq := same (10*x-12-x)
  rw [show x+(10*x-12-x)=10*x-12 by omega,
    show 2*(10*x-12)+24=10*(2*x) by omega,h.ten_count (by omega),
    h.seed_count (by omega)] at eq
  exact eq.symm

end IMark.Long.Rank.Phase14.Tail
