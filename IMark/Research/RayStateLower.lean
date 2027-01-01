import IMark.Research.RayStateUpper

/-!
# The matching lower bound for input m or input 5m

Reading the quotient by 5 needs at most 5(N+1) states. This converts
a prediction on the indices m into a prediction on the heaps 5m.
The constant and the even powers in the prefix obstruction are then
absorbed by shifting the scale by a fixed number of steps.
-/

namespace IMark.Long.OffsetGrid.StateCost

open Rank Complexity WeightBase

variable {u v b c N x y k X A m : Nat} {F f : Nat → Nat}

private theorem quotient (B x r : Nat) :
    (B*x+r)/5=B*(x/5)+(r+B*(x%5))/5 := by
  have e := congrArg (B*·) (Nat.mod_add_div x 5)
  simp only [Nat.mul_add,Nat.mul_left_comm B 5] at e
  rw [show B*x+r=r+B*(x%5)+5*(B*(x/5)) by omega,
    Nat.add_mul_div_left _ _ (by decide : 0 < 5),Nat.add_comm]

theorem divide (hb : 1 < b) (M : DigitMachine b N F) :
    Nonempty (DigitMachine b (5*(N+1)) (fun n => F (n/5))) := by
  let atQuot (x : Nat) := if x/5=0 then N else (M.state (x/5)).val
  let tag (x : Nat) := x%5+5*atQuot x
  apply realize tag
  · intro n
    apply pair_lt (Nat.mod_lt _ (by decide : 0 < 5))
    unfold atQuot
    split <;> have := (M.state (n/5)).isLt <;> omega
  intro x y same
  obtain ⟨low,high⟩ := pair_unique (Nat.mod_lt x (by decide : 0 < 5))
    (Nat.mod_lt y (by decide : 0 < 5)) same
  unfold atQuot at high
  split at high <;> split at high
  · rw [show x=y by omega]
  · have := (M.state (y/5)).isLt;omega
  · have := (M.state (x/5)).isLt;omega
  funext j r
  simp only [future,quotient,low]
  have bound : (r.val+b^j*(y%5))/5 < b^j := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 5)]
    exact pair_lt r.isLt (Nat.mod_lt _ (by decide))
  exact M.aligned_blocks hb (by omega) (by omega) (Fin.ext high) bound

def Tested (u v A X : Nat) (F f : Nat → Nat) :=
  ∀ m, 0 < m → A*m < X → value u v (5*m)=1 ∨ value u v (5*m)=2 →
    F (A*m)=f (value u v (5*m))

private theorem transfer (hb : 1 < b) (pick : A=1 ∨ A=5) (M : DigitMachine b N F)
    (test : Tested u v A X F f) :
    ∃ N' F', N' ≤ 10*N ∧ Nonempty (DigitMachine b N' F') ∧
      ∀ m, m < X → 5 ∣ m → value u v m=1 ∨ value u v m=2 →
        F' m=f (value u v m) := by
  have origin : value u v 0=0 := by
    rw [value_eq]
    have hn (a : Nat) : ¬(0 < a ∧ a=0) := by omega
    simp [moves,IMark.moves,divisions,mex_eq_zero_iff,hn]
  have positive (m : Nat) (score : value u v (5*m)=1 ∨ value u v (5*m)=2) : 0 < m := by
    by_cases e : m=0
    · simp [e,origin] at score
    omega
  rcases pick with rfl|rfl
  · have pos := (M.state 0).isLt
    refine ⟨_,_,by omega,divide hb M,?_⟩
    rintro _ cap ⟨m,rfl⟩ score
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
    simpa using test m (positive m score) (by omega) score
  refine ⟨N,F,by omega,⟨M⟩,?_⟩
  rintro _ cap ⟨m,rfl⟩ score
  exact test m (positive m score) cap score

theorem lower (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b) (h : Admits b c) :
    ∃ C : Nat, ∀ k A N, ∀ F f : Nat → Nat, A=1 ∨ A=5 → DigitMachine b N F → f 1 ≠ f 2 →
      Tested u v A ((b^2*c)^k) F f → (b*c)^k ≤ C*N := by
  obtain ⟨R,bound⟩ := prefix_states g fail hb h
  let d := b*c
  let D := b^2*c
  have pd : 0 < d := Nat.mul_pos (by omega) h.pos
  have large : 1 < D := Nat.lt_of_lt_of_le (Nat.one_lt_pow (by decide : 2 ≠ 0) hb)
    (Nat.le_mul_of_pos_right _ h.pos)
  refine ⟨d^(R+1)*10,?_⟩
  intro k A N F f pick M sep test
  have pos : 0 < N := by have := (M.state 0).isLt;omega
  by_cases small : k ≤ R+1
  · rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.pow_le_pow_right pd small) (Nat.le_mul_of_pos_right _ (by omega))
  let j := (k-R)/2
  have fit : R*D^(2*j) ≤ D^k := by
    have le : R ≤ D^R := Nat.le_of_lt (Nat.lt_pow_self large)
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by unfold j;omega)
  obtain ⟨N',F',size,⟨M'⟩,read⟩ := transfer hb pick M test
  have low := bound j N' F' f M' sep (fun m lt => read m (Nat.lt_of_lt_of_le lt fit))
  have room : k ≤ R+1+2*j := by unfold j;omega
  apply Nat.le_trans (Nat.pow_le_pow_right pd room)
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by unfold d;omega)

end IMark.Long.OffsetGrid.StateCost
