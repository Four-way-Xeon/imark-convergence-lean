import IMark.Research.RayLetterSparse

/-!
# Sharp automaticity after sparse changes

The higher and lower bounds match for any periodically coded two-prime
parity word with polylogarithmically many altered letters. In particular
the arithmetic parity word itself satisfies the estimate unconditionally.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthParity Complexity WeightBase

variable {A b c N d k B E r s X : Nat} {W F f : Nat → Nat} {h : Nat → Bool → Nat}

def Reports (W F f : Nat → Nat) (r s X : Nat) :=
  ∀ n, 0 < n → n < X → W n=r ∨ W n=s → F n=f (W n)

/-- The upper bound predicts every letter. The lower bound works even
if only the two letters r,s are tested through any separating coding. -/
def PrefixOrder (W : Nat → Nat) (b c r s : Nat) :=
  ∃ C : Nat, ∀ k X, (b^2*c)^k ≤ X → X ≤ (b^2*c)^(k+1) →
    (∃ N F, N ≤ C*(b*c)^k ∧ Nonempty (DigitMachine b N F) ∧ Fits W F X) ∧
    (∀ N, ∀ F f : Nat → Nat, DigitMachine b N F → f r ≠ f s →
      Reports W F f r s X → (b*c)^k ≤ C*N)

private theorem absorb (hd : 1 < d) (pn : 0 < N) (le : d^k ≤ E*(N+B*d^(k/2))) :
    d^k ≤ (2*E+2*(E*B)^2)*N := by
  rw [Nat.mul_add,← Nat.mul_assoc E] at le
  have lo := Nat.pow_le_pow_right (by omega : 0 < d) (by omega : k/2*2 ≤ k)
  rw [Nat.pow_mul,Nat.pow_two] at lo
  rw [Nat.add_mul,Nat.mul_assoc 2 E]
  by_cases large : 2*(E*B) ≤ d^(k/2)
  · have cmp := Nat.mul_le_mul_right (d^(k/2)) large
    rw [Nat.mul_assoc 2] at cmp
    omega
  have cmp := Nat.mul_le_mul_left (E*B) (by omega : d^(k/2) ≤ 2*(E*B))
  rw [Nat.mul_left_comm (E*B) 2,← Nat.pow_two] at cmp
  have := Nat.le_mul_of_pos_right (2*(E*B)^2) pn
  omega

theorem Sparse.upper (sp : Sparse W A h) (hb : 1 < b) (parts : Split b c) (pa : 0 < A) :
    ∃ C, ∀ k, ∃ N F, N ≤ C*(b*c)^k ∧ Nonempty (DigitMachine b N F) ∧
      Fits W F ((b^2*c)^k) := by
  let D := b^2*c
  let d := b*c
  have hd : 1 < d := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right b (parts.positive hb))
  obtain ⟨B,all⟩ := sp.budget hd D
  refine ⟨A*32+B+1,?_⟩
  intro k
  obtain ⟨es,cost,short,agree⟩ := all k
  have big : (b^2*c)^k ≤ 2^(D*k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))) k
  obtain ⟨F,M,read⟩ := finite_patch hb pa parts k _ big es short agree
  refine ⟨_,F,?_,M,read⟩
  have pos : 0 < d^k := Nat.pow_pos (by omega)
  have small := Nat.mul_le_mul_left B
    (Nat.pow_le_pow_right (by omega : 0 < d) (by omega : k/2 ≤ k))
  have cap := Nat.mul_le_mul_left A (by omega : 31*d^k+1 ≤ 32*d^k)
  rw [← Nat.mul_assoc A] at cap
  change A*(31*d^k+1)+es.length*(D*k)+1 ≤ (A*32+B+1)*d^k
  rw [Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_succ] at cost
  omega

theorem Sparse.lower (sp : Sparse W A h) (hb : 1 < b) (a : Admits b c) (pa : 0 < A) :
    ∃ C, ∀ k N, ∀ F f : Nat → Nat, DigitMachine b N F → f (h 0 false) ≠ f (h 0 true) →
      Reports W F f (h 0 false) (h 0 true) ((b^2*c)^k) → (b*c)^k ≤ C*N := by
  let D := b^2*c
  let d := b*c
  have hd : 1 < d := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right b a.pos)
  obtain ⟨B,all⟩ := sp.budget hd D
  refine ⟨2*charge A+2*(charge A*B)^2,?_⟩
  intro k N F f M sep read
  obtain ⟨es,cost,_,agree⟩ := all k
  have big : (b^2*c)^k ≤ 2^(D*k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))) k
  apply absorb hd (by have := (M.state 0).isLt;omega)
  have small := Nat.le_trans (Nat.le_mul_of_pos_right es.length (Nat.succ_pos _)) cost
  apply Nat.le_trans _ (Nat.mul_le_mul_left (charge A) (Nat.add_le_add_left small N))
  apply tradeoff (f := fun z => f (h 0 z)) hb a pa M es sep k
  intro m pm cap clear
  have pos := Nat.mul_pos pa pm
  have correct := agree _ pos (Nat.lt_of_lt_of_le cap big) clear
  rw [Nat.mul_mod_right] at correct
  have side : W (A*m)=h 0 false ∨ W (A*m)=h 0 true := by
    rw [correct];cases odd _ <;> simp
  rw [read (A*m) pos cap side,correct]

theorem Sparse.sharp (sp : Sparse W A h) (hb : 1 < b) (parts : Split b c)
    (a : Admits b c) (pa : 0 < A) : PrefixOrder W b c (h 0 false) (h 0 true) := by
  obtain ⟨C,top⟩ := sp.upper hb parts pa
  obtain ⟨L,low⟩ := sp.lower hb a pa
  refine ⟨C*(b*c)+L,?_⟩
  intro k X lo hi
  constructor
  · obtain ⟨N,F,size,M,read⟩ := top (k+1)
    rw [Nat.pow_succ',← Nat.mul_assoc] at size
    exact ⟨N,F,Nat.le_trans size (Nat.mul_le_mul_right _ (by omega)),M,
      fun n pos cap => read n pos (Nat.lt_of_lt_of_le cap hi)⟩
  intro N F f M sep read
  have bound := low k N F f M sep (fun n pos cap => read n pos (Nat.lt_of_lt_of_le cap lo))
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ (by omega))

/-- No game or convergence hypothesis occurs in this result. -/
theorem valuation (hb : 1 < b) (parts : Split b c) (a : Admits b c) :
    PrefixOrder (fun n => (odd n).toNat) b c 0 1 := by
  have sparse : Sparse (fun n => (odd n).toNat) 1 (fun _ z => z.toNat) := by
    exact ⟨0,0,fun _ => ⟨[],by simp,by simp,fun _ _ _ _ => rfl⟩⟩
  exact sparse.sharp hb parts a (by decide)

end IMark.Long.OffsetGrid.StateCost
