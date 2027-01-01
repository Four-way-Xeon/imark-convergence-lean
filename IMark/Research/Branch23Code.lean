import IMark.Research.Branch23Local

/-!
# A code distinguishing incomparable samples

Fix a lower cutoff A. Strip factors of two and three. Above the cutoff
18A-1 a result congruent to ±1 modulo 18 can be traced back uniquely,
even when the previous multiplier was 36. Below 18A-1 only the factors
of two and three are removed.
-/

namespace IMark.Long.Branch23

def code (A n : Nat) : Nat :=
  if n = 0 then 0
  else if 2 ∣ n then code A (n/2)
  else if 3 ∣ n then code A (n/3)
  else if 18*A ≤ n+1 ∧ n%18 = 17 then code A ((n+1)/18)
  else if 18*A ≤ n+1 ∧ n%18 = 1 then code A ((n-1)/18)
  else n
termination_by n
decreasing_by all_goals omega

variable {A n q t N : Nat}

theorem code_two (A n : Nat) : code A (2*n) = code A n := by
  by_cases z : n = 0
  · rw [z,Nat.mul_zero]
  rw [code,ite_eq_right (by omega),ite_eq_left (by omega),Nat.mul_div_cancel_left _ (by decide)]

theorem code_three (A n : Nat) : code A (3*n) = code A n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · rw [z,Nat.mul_zero]
    by_cases d : 2 ∣ n
    · obtain ⟨m,rfl⟩ := d
      rw [show 3*(2*m) = 2*(3*m) by omega,code_two,code_two,ih m (by omega)]
    rw [code,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.mul_div_cancel_left _ (by decide)]

theorem code_power (A j n : Nat) : code A (3^j*n) = code A n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ',Nat.mul_assoc,code_three,ih]

private theorem minus (hq : 0 < q) (lo : A ≤ q) : code A (18*q-1) = code A q := by
  rw [code,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    show (18*q-1+1)/18 = q by omega]

private theorem plus (hq : 0 < q) (lo : A ≤ q) : code A (18*q+1) = code A q := by
  rw [code,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),show (18*q+1-1)/18 = q by omega]

theorem Next.same (hq : 0 < q) (lo : A ≤ q) (h : Next q t) : code A t = code A q := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact code_two _ _
  · exact code_three _ _
  · rw [show 6*q = 2*(3*q) by omega,code_two,code_three]
  · exact minus hq lo
  · rw [show 36*q = 18*(2*q) by omega,minus (by omega) (by omega),code_two]
  · exact plus hq lo

theorem code_le (A n : Nat) : code A n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [code]
    split
    · omega
    split
    · exact Nat.le_trans (ih _ (by omega)) (by omega)
    split
    · exact Nat.le_trans (ih _ (by omega)) (by omega)
    split
    · exact Nat.le_trans (ih _ (by omega)) (by omega)
    split
    · exact Nat.le_trans (ih _ (by omega)) (by omega)
    omega

theorem code_factor (hq : 0 < q) (small : q+1 < 18*A) :
    ∃ i j, q = 2^i * 3^j * code A q ∧ ¬ 2 ∣ code A q ∧ ¬ 3 ∣ code A q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases e : 2 ∣ q
    · obtain ⟨m,rfl⟩ := e
      obtain ⟨i,j,eq,u,v⟩ := ih m (by omega) (by omega) (by omega)
      rw [code_two]
      refine ⟨i+1,j,?_,u,v⟩
      rw [Nat.pow_succ',Nat.mul_assoc 2 (2^i),Nat.mul_assoc 2,← eq]
    by_cases d : 3 ∣ q
    · obtain ⟨m,rfl⟩ := d
      obtain ⟨i,j,eq,u,v⟩ := ih m (by omega) (by omega) (by omega)
      rw [code_three]
      refine ⟨i,j+1,?_,u,v⟩
      rw [Nat.pow_succ',Nat.mul_left_comm (2^i) 3,Nat.mul_assoc 3,← eq]
    have a : code A q = q := by
      rw [code,ite_eq_right (by omega),ite_eq_right e,ite_eq_right d,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨0,0,by simp [a],by rwa [a],by rwa [a]⟩

/-- A single sample persists in every subsequent multiplicative window.
The code is fixed at the initial lower cutoff throughout. -/
theorem Hit.window (h : Hit q) (hq : 0 < q) (lo : A ≤ q) (target : q ≤ N) :
    ∃ t, N ≤ t ∧ t < 36*N ∧ Hit t ∧ code A t = code A q := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases e : q = N+1
    · exact ⟨q,by omega,by omega,h,rfl⟩
    obtain ⟨t,a,b,w,same⟩ := ih (by omega)
    by_cases u : N < t
    · exact ⟨t,by omega,by omega,w,same⟩
    obtain ⟨v,f,z⟩ := w.later (by omega)
    obtain ⟨l,r⟩ := f.bounds (by omega)
    exact ⟨v,by omega,by omega,z,(f.same (by omega) (by omega)).trans same⟩

end IMark.Long.Branch23
