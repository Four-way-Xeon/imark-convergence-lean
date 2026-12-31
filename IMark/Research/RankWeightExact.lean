import IMark.Research.RankWeight

/-!
# An exact minimum for the projection weight

For a zero m and n = 2^i 3^j m + 5t, the doubled cost plus two is

  2^i (3^j + 1) + 2t.

This is the cost of taking all the halvings before all the divisions by
three. The least such cost is exactly twice the weight plus two, on
every multiple of five and eventually on the other residues. In
particular the weight can increase by at most one per five steps.
-/

namespace IMark.Long.OffsetGrid

open Rank

variable {u v n m i j t c : Nat}

/-- The underflow convention in the two projections is harmless in
either of these cases. -/
def Safe (u v n : Nat) := 5 ∣ n ∨ 10*weight u v n ≤ n

private theorem attain (hs : Safe u v n) :
    ∃ i j m t : Nat, value u v m = 0 ∧ 2^i*(3^j*m)+t*5 = n ∧
      2^i*(3^j+1)+2*t ≤ 2*weight u v n+2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : value u v n = 0
    · exact ⟨0,0,n,0,hz,by simp,by simp⟩
    have hpos := weight_pos.mpr hz
    have hn : 0 < n := by have := weight_le u v n; omega
    unfold Safe at hs
    rw [weight_eq hz, Nat.min_def] at hs ⊢
    split at hs
    · rename_i he
      rw [ite_eq_left he]
      have lower : Safe u v (half n) := by
        unfold Safe
        rcases hs with hd|hd
        · left; unfold half; omega
        right
        unfold half at *
        omega
      obtain ⟨i,j,m,t,hm,hi,hc⟩ := ih (half n) (half_lt hn) lower
      refine ⟨i+1,j,m,2*t+n%2,hm,?_,?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm (2^i), Nat.mul_assoc]
        unfold half at hi
        omega
      rw [Nat.pow_succ, Nat.mul_comm (2^i), Nat.mul_assoc]
      omega
    · rename_i he
      rw [ite_eq_right he]
      have lower : Safe u v (third n) := by
        unfold Safe
        rcases hs with hd|hd
        · left; unfold third; omega
        right
        unfold third at *
        omega
      obtain ⟨i,j,m,t,hm,hi,hc⟩ := ih (third n) (third_lt hn) lower
      refine ⟨i,j+1,m,3*t+(2*n)%3,hm,?_,?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm (3^j), Nat.mul_assoc, Nat.mul_left_comm (2^i) 3]
        unfold third at hi
        have hb : (3*third n + (2*n)%3*5 = n) := by unfold third; omega
        unfold third at hb
        omega
      have hp := Nat.pow_pos (n := i) (by decide : 0 < 2)
      rw [Nat.pow_succ, Nat.mul_comm (3^j), Nat.mul_succ (2^i), Nat.mul_left_comm (2^i) 3]
      rw [Nat.mul_succ (2^i)] at hc
      omega

private theorem upper (g : Star u v) (hz : value u v m = 0)
    (he : 2^i*(3^j*m)+t*5 = n) : 2*weight u v n+2 ≤ 2^i*(3^j+1)+2*t :=
  factor_cost g.pos.1 g.pos.2 (by unfold Star at g; omega) hz (Factor.one.two.pow i) he

theorem minimum (g : Star u v) (hs : Safe u v n) :
    ∃ i j m t : Nat, value u v m = 0 ∧ 2^i*(3^j*m)+t*5 = n ∧
      2^i*(3^j+1)+2*t = 2*weight u v n+2 := by
  obtain ⟨i,j,m,t,hz,he,hc⟩ := attain hs
  exact ⟨i,j,m,t,hz,he,Nat.le_antisymm hc (upper g hz he)⟩

theorem weight_iff (g : Star u v) (hs : Safe u v n) (c : Nat) :
    weight u v n ≤ c ↔
    ∃ i j m t : Nat, value u v m = 0 ∧ 2^i*(3^j*m)+t*5 = n ∧
      2^i*(3^j+1)+2*t ≤ 2*c+2 := by
  constructor
  · intro h
    obtain ⟨i,j,m,t,hz,he,hc⟩ := minimum g hs
    exact ⟨i,j,m,t,hz,he,by omega⟩
  · rintro ⟨i,j,m,t,hz,he,hc⟩
    have := upper g hz he
    omega

theorem eventually_safe (g : Star u v) : ∃ N, ∀ n, N ≤ n → Safe u v n := by
  obtain ⟨N,hN⟩ := away g 10
  refine ⟨N,?_⟩
  intro n hn
  by_cases hd : 5 ∣ n
  · exact Or.inl hd
  exact Or.inr (hN n hn hd)

theorem increase (g : Star u v) (hs : Safe u v n) (t : Nat) :
    weight u v (n+t*5) ≤ weight u v n+t := by
  obtain ⟨i,j,m,a,hz,he,hc⟩ := minimum g hs
  have hu := upper g (i := i) (j := j) (t := a+t) (n := n+t*5) hz
    (by rw [Nat.add_mul, ← Nat.add_assoc, he])
  omega

end IMark.Long.OffsetGrid
