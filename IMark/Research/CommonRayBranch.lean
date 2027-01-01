import IMark.Research.CommonRayPrefix
import IMark.Research.CommonRayWindow
import IMark.Research.Branch23LowResult

/-!
# One common slope bound from two separate counts

The packing in the second game detects a distinct terminal event
for each of the 392606 samples. This upgrades the joint estimates
even though the certified sample sizes in the two games differ.
-/

namespace IMark.Long.CommonRay

open CommonThin Rank.Phase14 Density
open scoped Classical

variable {a b q : Nat}

theorem Rules.charged (h : Rules a b) :
    1963330 ≤ coefficient a b ∧
      (coefficient a b=1963330 ∨ 1963333 ≤ coefficient a b) := by
  have x := OutcomeLoss.Direction.seeds14 OutcomeLoss.hundred14 h.first
  have y : 392606≤ends b :=
    Branch23.Low.terminal_count (P:=RayCounts.terminal) h.second (fun _ hit => hit)
  have z := ends_le b
  unfold coefficient
  by_cases he : eventCount b=392606
  · by_cases hr : Tail.seeds a=100 <;> omega
  omega

theorem Exact.charged (h : Exact q) :
    1963330 ≤ q ∧ (q=1963330 ∨ 1963333 ≤ q) := by
  obtain ⟨a,b,f⟩ := rules_iff.mp (failure_iff_exact.mpr ⟨q,h⟩)
  rw [h.unique f.has_exact]
  exact f.charged

open OutcomeLoss

/-- Every block of ten ternary scales pays the same excess.
The estimate is still valid when one of the games is pointwise. -/
theorem block_floor {p n : Nat} (l : threshold p ≤ n) (low : ∀ q, Exact q → p≤q)
    (k : Nat) :
    24*(n*3^(10*k)-n)+10*k*p ≤ wins (120*n-6) (120*(n*3^(10*k)-n)) := by
  have pos : 0<n := Nat.le_trans (Nat.pow_pos (by decide)) l
  induction k with
  | zero => simp
  | succ k ih =>
    have big := Nat.le_mul_of_pos_right n (Nat.pow_pos (n:=10*k) (by decide : 0<3))
    have step := read_floor (n:=n*3^(10*k)) (Nat.le_trans l big) low
    unfold read baseline blockLength at step
    unfold wins at step ih ⊢
    rw [Nat.mul_succ,Nat.pow_add,show 3^10=59049 from by decide,← Nat.mul_assoc,
      show 120*(n*3^(10*k)*59049-n)=120*(n*3^(10*k)-n)+59048*(120*(n*3^(10*k))) by omega,
      total_add,show 120*n-6+120*(n*3^(10*k)-n)=120*(n*3^(10*k))-6 by omega,Nat.add_mul]
    omega

/-- An arbitrary interval that contains these complete blocks
loses at most four units at each of its two sides. -/
theorem inside_floor {p n A B : Nat} (l : threshold p ≤ n)
    (low : ∀ q, Exact q → p≤q) (k : Nat)
    (lo : A≤120*n-6) (hi : 120*(n*3^(10*k))-6≤B) :
    B-A+5*(10*k*p)≤5*wins A (B-A)+8 := by
  have pos : 0<n := Nat.le_trans (Nat.pow_pos (by decide)) l
  have big := Nat.le_mul_of_pos_right n (Nat.pow_pos (n:=10*k) (by decide : 0<3))
  let Y := 120*n-6
  let Z := 120*(n*3^(10*k))-6
  have a := floor A (Y-A)
  have b := block_floor l low k
  have c := floor Z (B-Z)
  have eq := total_add bit A (Y-A) (B-Y)
  have er := total_add bit Y (120*(n*3^(10*k)-n)) (B-Z)
  unfold Y Z at *
  rw [show 120*n-6-A+(B-(120*n-6))=B-A by omega,Nat.add_sub_of_le lo] at eq
  rw [show 120*(n*3^(10*k)-n)+(B-(120*(n*3^(10*k))-6))=B-(120*n-6) by omega,
    show 120*n-6+120*(n*3^(10*k)-n)=120*(n*3^(10*k))-6 by omega] at er
  unfold wins at *
  omega

def price (p : Nat) := 5*p*(1731*(10*p+1)+16)+8

theorem prefix_floor (p : Nat) (low : ∀ q, Exact q → p≤q)
    (j N : Nat) (lo : 3^j≤N) :
    N+5*p*j ≤ 5*wins 0 N+price p := by
  let K := 1731*(10*p+1)+2
  let k := (j-K-5)/10
  have budget : 5*p*j ≤ 5*(10*k*p)+5*p*(K+14) := by
    rw [show 5*(10*k*p)=5*p*(10*k) by ac_rfl,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by unfold k;omega)
  have add : price p=5*p*(K+14)+8 := rfl
  rw [add]
  by_cases small : j<K+5
  · have z : k=0 := by unfold k;omega
    rw [z,Nat.mul_zero,Nat.zero_mul,Nat.mul_zero] at budget
    have := floor 0 N
    omega
  have hi : 120*(threshold p*3^(10*k))-6≤N := by
    have h := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3)
      (by unfold k;omega : 5+(K+10*k)≤j)) lo
    rw [Nat.pow_add,show 3^5=243 from by decide,Nat.pow_add] at h
    change 120*(3^K*3^(10*k))-6≤N
    omega
  have h := inside_floor (p:=p) (Nat.le_refl _) low k (Nat.zero_le _) hi
  rw [Nat.sub_zero] at h
  omega

theorem charged (j N : Nat) (lo : 3^j≤N) :
    N+9816650*j ≤ 5*wins 0 N+333621245973982558 :=
  prefix_floor 1963330 (fun _ h => h.charged.1) j N lo

end IMark.Long.CommonRay
