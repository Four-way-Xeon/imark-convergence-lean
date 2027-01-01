import IMark.Research.Neighbours23Uniform

/-!
# The same return prefix at every power of a smooth base

When b is a product of powers of two and three, a sufficiently large
rectangle contains all the powers of b up to any fixed exponent.
A finite automaton has only finitely many possible shortest failing
suffix lengths, so the test through one fixed exponent is decisive.

Thus a deep right patch hypothesis and an automaton give return
prefixes in every digit cylinder. At a return prefix q, each positive
suffix of every length has the same outcome as the suffix by itself.
The outcome of the prefix is deliberately left unspecified.
-/

namespace IMark.Long.Neighbours23

open Complexity GrowthSquare

variable {b N x y k D : Nat} {f : Nat → Nat}

/-- At every scale, agreement starts one position after the centre. -/
def Return (b x : Nat) : Prop := ∀ k, Same (b^k*x) 0 (b^k)

private theorem same_state (M : DigitMachine b N f) (reads : ∀ n, Z n ↔ f n = 0)
    (hb : 1 < b) (hx : 0 < x) (hy : 0 < y) (eq : M.state x = M.state y) (k : Nat) :
    Same (b^k*x) 0 (b^k) ↔ Same (b^k*y) 0 (b^k) := by
  unfold Same
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  apply forall_congr'
  intro ht
  rw [reads,reads (b^k*y+t),M.aligned_blocks hb hx hy eq ht]

private theorem bounded (P : Nat → Nat → Prop) (R : Nat) :
    ∃ L, ∀ i < R, (∃ k, P i k) → ∃ k, k ≤ L ∧ P i k := by
  induction R with
  | zero => exact ⟨0,by intros; omega⟩
  | succ R ih =>
    obtain ⟨L,get⟩ := ih
    by_cases yes : ∃ k, P R k
    · obtain ⟨k,p⟩ := yes
      refine ⟨L+k,?_⟩
      intro i hi e
      by_cases top : i = R
      · exact ⟨k,by omega,by rwa [top]⟩
      obtain ⟨j,hj,q⟩ := get i (by omega) e
      exact ⟨j,by omega,q⟩
    · refine ⟨L,?_⟩
      intro i hi e
      have ne : i ≠ R := fun hr => yes (hr ▸ e)
      exact get i (by omega) e

theorem return_test (M : DigitMachine b N f) (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) :
    ∃ L, ∀ x, 0 < x → (∀ k, k ≤ L → Same (b^k*x) 0 (b^k)) → Return b x := by
  let P := fun i k => ∃ y, 0 < y ∧ (M.state y).val = i ∧ ¬ Same (b^k*y) 0 (b^k)
  obtain ⟨L,get⟩ := bounded P N
  refine ⟨L,?_⟩
  intro x hx ok k
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,hr,y,hy,eq,no⟩ := get _ (M.state x).isLt ⟨k,x,hx,rfl,bad⟩
  exact no ((same_state M reads hb hy hx (Fin.ext eq) r).mpr (ok r hr))

/-- A fixed return can be chosen strictly above any starting threshold. -/
theorem Deep.returns (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b)
    (smooth : ∃ a c : Nat, b = 2^a*3^c) (A h : Nat) :
    ∃ x, A < x ∧ ∀ i j, i ≤ h → j ≤ h → Return b (place x i j) := by
  obtain ⟨a,c,eq⟩ := smooth
  obtain ⟨L,test⟩ := return_test M reads hb
  obtain ⟨x,hx,_,copy⟩ := deep.copies true A (a*L+c*L+h) (b^L)
  refine ⟨x,hx,?_⟩
  intro i j hi hj
  apply test _ (GrowthSquare.pos (by omega) _ _)
  intro k hk
  have ha := Nat.mul_le_mul_left a hk
  have hc := Nat.mul_le_mul_left c hk
  have pos : b^k*place x i j = place x (a*k+i) (c*k+j) := by
    unfold place
    rw [eq,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.pow_add,Nat.pow_add]
    ac_rfl
  rw [pos]
  exact (copy _ _ (by omega) (by omega)).trim (Nat.pow_le_pow_right (by omega) hk)

/-- Every positive prefix can be extended by the very same number
of digits to a prefix which works at every scale. -/
theorem Deep.returns_everywhere (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b)
    (smooth : ∃ a c : Nat, b = 2^a*3^c) (h : Nat) :
    ∃ L, ∀ p, 0 < p → ∃ s, s < b^L ∧
      ∀ i j, i ≤ h → j ≤ h → Return b (place (b^L*p+s) i j) := by
  obtain ⟨C,recog⟩ := SmoothPrefix.joint_code M hb (6^h)
  obtain ⟨L,find⟩ := C.hit hb
  refine ⟨L,?_⟩
  intro p hp
  apply find (fun q => ∀ i j, i ≤ h → j ≤ h → Return b (place q i j)) _ _ p hp
  · intro x y hx hy eq ret i j hi hj k t ht lt
    have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have le : 2^i*3^j ≤ 6^h := by
      rw [show 6 = 2*3 by rfl,Nat.mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
        (Nat.pow_le_pow_right (by decide) hj)
    have e := recog x y hx hy eq _ pos le k t lt
    have same : Z (b^k*place x i j+t) ↔ Z (b^k*place y i j+t) := by
      unfold place
      rw [reads,reads,e]
    exact same.trans (ret _ _ hi hj _ _ ht lt)
  · intro D A
    obtain ⟨x,hx,ret⟩ := deep.returns M reads hb smooth A (D+h)
    refine ⟨x,hx,?_⟩
    intro i j hi hj r s hr hs
    rw [show place (2^i*3^j*x) r s = place x (i+r) (j+s) by
      unfold place; rw [Nat.pow_add,Nat.pow_add]; ac_rfl]
    exact ret _ _ (by omega) (by omega)

theorem Deep.ternary_return (deep : Deep true) (M : DigitMachine 3 N f)
    (reads : ∀ n, Z n ↔ f n = 0) :
    ∃ x, 0 < x ∧ Return 3 x ∧ Return 3 (2*x) := by
  obtain ⟨x,hx,copy⟩ := deep.returns M reads (by decide) ⟨0,1,rfl⟩ 0 1
  exact ⟨x,hx,by simpa [place] using copy 0 0 (by decide) (by decide),
    by simpa [place] using copy 1 0 (by decide) (by decide)⟩

end IMark.Long.Neighbours23
