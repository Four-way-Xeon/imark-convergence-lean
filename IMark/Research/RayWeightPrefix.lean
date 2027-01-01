import IMark.Research.RayWeightNet

/-!
# Finite smooth divisors covering one digit cylinder

Fix a base b and a positive prefix p. Each sufficiently large x can be
divided by a member D of a fixed finite set of products of powers of two
and three so that the quotient begins with p. One can prescribe D modulo
five as any fixed power of two. The suffix can be required to have any
given minimum length.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

variable {p b M x i j : Nat}

private theorem scale (hb : 1 < b) (hm : 0 < M) (low : M ≤ x) :
    ∃ k, M*b^k ≤ x ∧ x < M*b^(k+1) := by
  have larger (n : Nat) (hn : 0 < n) : n < n*b := by
    have lt := Nat.mul_lt_mul_of_pos_left hb hn
    rwa [Nat.mul_one] at lt
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases first : M=x+1
    · refine ⟨0,by simp [first],?_⟩
      simpa [← first] using larger M hm
    obtain ⟨k,lo,hi⟩ := ih (by omega)
    by_cases inside : x+1 < M*b^(k+1)
    · exact ⟨k,by omega,inside⟩
    refine ⟨k+1,by omega,?_⟩
    rw [Nat.pow_succ b (k+1),← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt hi (larger _ (by omega))

private theorem mod_four (i j : Nat) :
    (2^(4*i)*3^(4*j))%5 = 1 := by
  have one (d : Nat) (hd : d^4%5=1) (k : Nat) : d^(4*k)%5=1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih,hd]
  rw [Nat.mul_mod,one 2 (by decide),one 3 (by decide)]

structure Window (p b s D x k : Nat) : Prop where
  smooth : ∃ i j, D = 2^i*3^j
  residue : D%5 = 2^s%5
  low : D*(p*b^k) ≤ x
  high : x < D*((p+1)*b^k)

theorem windows (hb : 1 < b) (hp : 0 < p) (s : Nat) :
    ∃ C, ∀ K, ∃ A, ∀ x, A ≤ x → ∃ D k, D ≤ C ∧ K ≤ k ∧ Window p b s D x k := by
  obtain ⟨_,N,net⟩ := WeightNet.dense p 4 (2^s) hp (by decide) (Nat.pow_pos (by decide))
  let M := (N+1)*p
  have hm : 0 < M := Nat.mul_pos (Nat.succ_pos _) hp
  refine ⟨(N+1)*b,?_⟩
  intro K
  refine ⟨M*b^K,?_⟩
  intro x large
  have low : M ≤ x := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) large
  obtain ⟨k,lo,hi⟩ := scale hb hm low
  have hs : K ≤ k := by
    apply Nat.le_of_not_gt
    intro bad
    have le := Nat.pow_le_pow_right (show 0 < b by omega) (show k+1 ≤ K by omega)
    exact Nat.not_le_of_gt hi (Nat.le_trans (Nat.mul_le_mul_left M le) large)
  let t := p*b^k
  have pos : 0 < t := Nat.mul_pos hp (Nat.pow_pos (by omega))
  let n := x/t
  have nl : N+1 ≤ n := (Nat.le_div_iff_mul_le pos).mpr (by
    unfold t; rw [← Nat.mul_assoc]; exact lo)
  have top : n < (N+1)*b := (Nat.div_lt_iff_lt_mul pos).mpr (by
    unfold t
    rw [show (N+1)*b*(p*b^k)=M*b^(k+1) by unfold M;rw [Nat.pow_succ];ac_rfl]
    exact hi)
  obtain ⟨i,j,_,le,near⟩ := net n (by omega)
  let D := 2^(4*i)*3^(4*j)*2^s
  refine ⟨D,k,Nat.le_trans le (Nat.le_of_lt top),hs,?_,?_,?_,?_⟩
  · exact ⟨4*i+s,4*j,by unfold D; rw [Nat.pow_add]; ac_rfl⟩
  · unfold D
    rw [Nat.mul_mod,mod_four,Nat.one_mul,Nat.mod_mod]
  · exact (Nat.le_div_iff_mul_le pos).mp le
  · have lt : x < (n+1)*t := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self n)
    refine Nat.lt_of_lt_of_le lt ?_
    calc
      (n+1)*t = p*(n+1)*b^k := by unfold t; ac_rfl
      _ ≤ (p+1)*D*b^k := Nat.mul_le_mul_right _ near
      _ = _ := by ac_rfl

end IMark.Long.OffsetGrid.WeightPrefix
