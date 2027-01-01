import IMark.Research.RayLetterStars

/-!
# Encoding parity by a fixed residue and changing sparse positions

For any positive modulus A the coding rule may depend on both the
residue of n modulo A and the parity of v₂(n)+v₃(n). It only has to
distinguish the two parities on residue zero. On each initial interval
of length 2^j, at most C·(j+1)^p exceptions are allowed, with completely
arbitrary new letters. The property is independent of the input base.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthBits GrowthParity Complexity

variable {A b c N d k C p D : Nat} {F W : Nat → Nat} {h : Nat → Bool → Nat}

/-- The bound concerns all positive indices n < 2^j. -/
def Sparse (W : Nat → Nat) (A : Nat) (h : Nat → Bool → Nat) :=
  ∃ C p : Nat, ∀ j, ∃ es : List Nat, es.length ≤ C*(j+1)^p ∧
    (∀ n ∈ es, n < 2^j) ∧
    ∀ n, 0 < n → n < 2^j → n ∉ es → W n=h (n%A) (odd n)

def Fits (W F : Nat → Nat) (X : Nat) :=
  ∀ n, 0 < n → n < X → F n=W n

def decoded (A : Nat) (h : Nat → Bool → Nat) (F : Nat → Nat) (n : Nat) :=
  h (n%A) (F n == 2)

theorem remember (hb : 1 < b) (pa : 0 < A) (M : DigitMachine b N F)
    (h : Nat → Bool → Nat) :
    Nonempty (DigitMachine b (A*(N+1)) (decoded A h F)) := by
  let code (n : Nat) := if n=0 then N else (M.state n).val
  let tag (n : Nat) := n%A+A*code n
  apply realize tag
  · intro n
    apply pair_lt (Nat.mod_lt n pa)
    unfold code
    split <;> have := (M.state n).isLt <;> omega
  intro x y eq
  obtain ⟨res,same⟩ := pair_unique (Nat.mod_lt x pa) (Nat.mod_lt y pa) eq
  unfold code at same
  split at same <;> split at same
  · rw [show x=y by omega]
  · have := (M.state y).isLt;omega
  · have := (M.state x).isLt;omega
  funext j r
  have agree := M.aligned_blocks hb (by omega) (by omega) (Fin.ext same) r.isLt
  unfold future decoded
  rw [agree,Nat.add_mod,Nat.add_mod (b^j*y),Nat.mul_mod,Nat.mul_mod (b^j) y,res]

/-- A direct bound in terms of the actual list of exceptions. -/
theorem finite_patch (hb : 1 < b) (pa : 0 < A) (parts : Split b c) (k j : Nat)
    (big : (b^2*c)^k ≤ 2^j) (es : List Nat) (short : ∀ n ∈ es, n < 2^j)
    (agree : ∀ n, 0 < n → n < 2^j → n ∉ es → W n=h (n%A) (odd n)) :
    ∃ F, Nonempty (DigitMachine b (A*(31*(b*c)^k+1)+es.length*j+1) F) ∧
      Fits W F ((b^2*c)^k) := by
  let X := (b^2*c)^k
  let G := decoded A h (forecast X)
  let F (n : Nat) := if n ∈ es then W n else G n
  obtain ⟨M⟩ := forecast_machine parts hb k
  obtain ⟨M'⟩ := remember hb pa M h
  refine ⟨F,patch hb M' es ?_ (fun _ no => ite_eq_right no),?_⟩
  · exact fun n mem => Nat.lt_of_lt_of_le (short n mem) (Nat.pow_le_pow_left hb j)
  intro n pos cap
  unfold F
  split
  · rfl
  next no =>
    rw [agree n pos (Nat.lt_of_lt_of_le cap big) no]
    unfold G decoded forecast
    rw [ite_eq_left (by exact cap : n < X)]
    cases odd n <;> rfl

private theorem polynomial (hd : 1 < d) (D q k : Nat) (pq : 0 < q) :
    (D*k+1)^q ≤ ((D+1)*(2*q))^q*d^(k/2) := by
  let w := 2*q
  have pw : 0 < w := by unfold w;omega
  have lt : k/w < d^(k/w) := Nat.lt_pow_self hd
  have top : k+1 ≤ w*d^(k/w) := by
    have hi := Nat.lt_mul_div_succ k pw
    exact Nat.le_trans hi (Nat.mul_le_mul_left w lt)
  have le : D*k+1 ≤ (D+1)*(k+1) := by rw [Nat.mul_succ,Nat.add_mul];omega
  have u := Nat.le_trans le (Nat.mul_le_mul_left (D+1) top)
  rw [← Nat.mul_assoc] at u
  have cap := Nat.pow_le_pow_left u q
  rw [Nat.mul_pow,← Nat.pow_mul d] at cap
  have l := Nat.div_mul_le_self k w
  rw [show k/w*w=2*(k/w*q) by unfold w;ac_rfl] at l
  exact Nat.le_trans cap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem Sparse.budget (s : Sparse W A h) (hd : 1 < d) (D : Nat) :
    ∃ B, ∀ k, ∃ es : List Nat, es.length*(D*k+1) ≤ B*d^(k/2) ∧
      (∀ n ∈ es, n < 2^(D*k)) ∧
      ∀ n, 0 < n → n < 2^(D*k) → n ∉ es → W n=h (n%A) (odd n) := by
  obtain ⟨C,p,all⟩ := s
  refine ⟨C*((D+1)*(2*(p+1)))^(p+1),?_⟩
  intro k
  obtain ⟨es,len,short,agree⟩ := all (D*k)
  refine ⟨es,?_,short,agree⟩
  have le := Nat.mul_le_mul_right (D*k+1) len
  rw [Nat.mul_assoc,← Nat.pow_succ] at le
  rw [Nat.mul_assoc]
  exact Nat.le_trans le (Nat.mul_le_mul_left _ (polynomial hd D (p+1) k (by omega)))

end IMark.Long.OffsetGrid.StateCost
