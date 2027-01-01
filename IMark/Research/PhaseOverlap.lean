import IMark.Research.PhaseAverage

/-!
# Two near dilations with distinct phases

Use one large interval for every original position. If its phase is
nonzero, two very close multipliers that differ modulo five predict
incompatible phases on their common image. At least three quarters
of the smaller interval lie in the overlap. Summing over the original
positions charges all nonzero phases to the two averaged errors.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity Cascade.Change GrowthCloud OffsetGrid

variable {u v a b n A N s : Nat} {B : Nat → Nat → Nat}

private theorem smooth_factor (h : PhaseScale.Smooth a) : Factor a := by
  obtain ⟨i,j,rfl⟩ := h
  exact ((Factor.one.two.two).pow i).mul ((Factor.one.three).pow j)

/-- The near pair may be chosen separately for each finite interval. -/
theorem close (M : Nat) (hp : 0 < M) :
    ∃ a b : Nat, Factor a ∧ Factor b ∧ a < b ∧ a%5 ≠ b%5 ∧ M*b < (M+1)*a := by
  obtain ⟨a,b,h₁,h₂,lt,e,_⟩ := PhaseScale.close M hp
  have ha := smooth_factor h₁
  have hb := smooth_factor h₂
  by_cases same : a%5 = b%5
  · obtain ⟨k,lo,hi,_⟩ := PhaseScale.overtakes ha.pos lt
    have diff : (2*a^(k+1))%5 ≠ (b^(k+1))%5 := by
      have eq : (a^(k+1))%5 = (b^(k+1))%5 := by rw [Nat.pow_mod,same,← Nat.pow_mod]
      have := (ha.pow (k+1)).unit
      omega
    have ne : 2*a^(k+1) ≠ b^(k+1) := fun h => diff (by rw [h])
    refine ⟨_,_,(ha.pow (k+1)).two,hb.pow (k+1),by omega,diff,?_⟩
    calc
      M*b^(k+1) = M*b*b^k := by rw [Nat.pow_succ]; ac_rfl
      _ < ((M+1)*a)*b^k := Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos hb.pos)
      _ < ((M+1)*a)*(2*a^k) := Nat.mul_lt_mul_of_pos_left lo (Nat.mul_pos (by omega) ha.pos)
      _ = (M+1)*(2*a^(k+1)) := by rw [Nat.pow_succ]; ac_rfl
  exact ⟨a,b,ha,hb,lt,same,e⟩

private theorem disagree {r : Nat} (diff : a%5 ≠ b%5) (nz : r%5 ≠ 0) :
    (a*r)%5 ≠ (b*r)%5 := by
  rw [Nat.mul_mod, Nat.mul_mod b]
  have : r%5 = 1 ∨ r%5 = 2 ∨ r%5 = 3 ∨ r%5 = 4 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> omega

private theorem charge (u v : Nat) (pos : 0 < a) (lt : a < b) (diff : a%5 ≠ b%5)
    (near : 4*(b-a)*n ≤ a) :
    3*a*wrong u v n ≤ 4*(total (error u v a) (a*n) a + total (error u v b) (b*n) b) := by
  unfold wrong
  split
  · simp
  rename_i away
  have order := Nat.mul_le_mul_right n (Nat.le_of_lt lt)
  rw [Nat.mul_assoc, Nat.mul_sub_right_distrib] at near
  let len := a*n+a-b*n
  have room : 3*a ≤ 4*len := by unfold len;omega
  have pay : len ≤ total (fun x => error u v a x + error u v b x) (b*n) len := by
    have c : total (fun _ => 1) (b*n) len = len := by rw [const,Nat.mul_one]
    refine Nat.le_trans (Nat.le_of_eq c.symm) (mono ?_)
    intro x lx hx
    have decode (d : Nat) (hd : 0 < d) (lo : d*n ≤ x) (hi : x < d*n+d) : x/d = n := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        rwa [Nat.mul_comm,Nat.mul_succ]
      apply (Nat.le_div_iff_mul_le hd).mpr
      rwa [Nat.mul_comm]
    have da := decode a pos (by omega) (by unfold len at hx; omega)
    have db := decode b (by omega) lx (by unfold len at hx; omega)
    have clash := disagree diff away
    rw [error,error,da,db]
    split <;> split <;> omega
  rw [add] at pay
  have l := within (error u v a) order (show b*n+len ≤ a*n+a by unfold len;omega)
  have r := within (error u v b) (Nat.le_refl _)
    (show b*n+len ≤ b*n+b by unfold len;omega)
  omega

private theorem sum_charge (u v A N : Nat) (pos : 0 < a) (lt : a < b)
    (diff : a%5 ≠ b%5) (near : 4*(b-a)*(A+N) ≤ a) :
    3*a*total (wrong u v) A N ≤ 4*(faults u v a A N+faults u v b A N) := by
  induction N generalizing A with
  | zero => simp [total,faults]
  | succ N ih =>
    have head := charge u v pos lt diff (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right A (N+1))) near)
    have tail := ih (A+1) (by rw [show A+1+N=A+(N+1) by omega];exact near)
    unfold faults at tail ⊢
    rw [total,Nat.mul_add (3*a),Nat.mul_succ a N,Nat.mul_succ b N,
      Nat.add_comm (a*N),Nat.add_comm (b*N),total_add,total_add,
      ← Nat.mul_succ a A,← Nat.mul_succ b A,Nat.succ_eq_add_one]
    omega

/-- Total disagreement with phase zero is at most three times the
single-scale error budget, regardless of the interval location. -/
theorem phases (g : Star u v) (budget : Budget u v s B) (A N : Nat) :
    total (wrong u v) A N ≤ 3*((2*s+1)*B A N) := by
  obtain ⟨a,b,ha,hb,lt,diff,near⟩ := close (4*(A+N+1)) (by omega)
  have gap : 4*(b-a)*(A+N+1) ≤ a := by
    rw [Nat.succ_mul (4*(A+N+1)) a] at near
    rw [show 4*(b-a)*(A+N+1) = 4*(A+N+1)*(b-a) by ac_rfl, Nat.mul_sub]
    omega
  have small := Nat.le_trans (Nat.mul_le_mul_left (4*(b-a))
    (show 1 ≤ A+N+1 by omega)) gap
  have use := sum_charge u v A N ha.pos lt diff
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) gap)
  have left := scaled g budget ha A N
  have right := scaled g budget hb A N
  have limit := Nat.mul_le_mul_right ((2*s+1)*B A N) (show 4*b ≤ 5*a by omega)
  rw [Nat.mul_assoc 4,Nat.mul_assoc 5] at limit
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3) ha.pos)
  rw [Nat.mul_assoc 3 a (3 * _),Nat.mul_left_comm a 3]
  omega

theorem mismatch_bound (g : Star u v) (budget : Budget u v s B) (A N : Nat) :
    total (mismatch u v) A N ≤ (6*s+4)*B A N := by
  have le := mono (A := A) (N := N) (fun x _ _ => mistake g x)
  rw [add] at le
  have := budget.covers A N
  have := phases g budget A N
  rw [Nat.add_mul, Nat.mul_assoc]
  rw [Nat.add_mul, Nat.mul_assoc] at this
  omega

end IMark.Long.PhaseAverage
