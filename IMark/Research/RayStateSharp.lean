import IMark.Research.RayStateLower

/-!
# Sharp finite-prefix state complexity under pointwise failure

Write b=2^r 3^s c with gcd(c,6)=1. At every cutoff X between
(b²c)^k and (b²c)^(k+1) inclusive, the optimum is within a fixed
factor of (bc)^k. The upper bound recovers exact centre values.
The lower bound needs only to separate scores one and two there.

The two extreme cases require no logarithms in the statement:
the optimum has square-root order in a 2,3-smooth base, and
two-thirds power order in a base prime to six.
-/

namespace IMark.Long.OffsetGrid.StateCost

open Rank Complexity WeightBase

variable {u v b c D X k A N p q : Nat}

/-- Either choice of input A*m is allowed. A=1 reads the centre index,
while A=5 reads the heap itself and imposes no conditions at other heaps. -/
def Order (u v b c : Nat) :=
  ∃ C : Nat, ∀ k X A, (b^2*c)^k ≤ X → X ≤ (b^2*c)^(k+1) → A=1 ∨ A=5 →
    (∃ N, N ≤ C*(b*c)^k ∧ Solves u v b A X N) ∧
    (∀ N, ∀ F f : Nat → Nat, DigitMachine b N F → f 1 ≠ f 2 →
      Tested u v A X F f → (b*c)^k ≤ C*N)

/-- The exponent p/q, using only integer inequalities. -/
def PowerLaw (u v b p q : Nat) :=
  ∃ C : Nat, ∀ X A, 0 < X → A=1 ∨ A=5 →
    (∃ N, N^q ≤ C*X^p ∧ Solves u v b A X N) ∧
    (∀ N, ∀ F f : Nat → Nat, DigitMachine b N F → f 1 ≠ f 2 →
      Tested u v A X F f → X^p ≤ C*N^q)

theorem sharp (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b)
    (h : Split b c) (a : Admits b c) : Order u v b c := by
  obtain ⟨U,top⟩ := upper g fail hb h
  obtain ⟨L,bottom⟩ := lower g fail hb a
  refine ⟨U*(b*c)+L,?_⟩
  intro k X A lo hi pick
  constructor
  · obtain ⟨N,size,reads⟩ := top (k+1) A pick
    refine ⟨N,?_,reads.shorten hi⟩
    rw [Nat.pow_succ',← Nat.mul_assoc] at size
    exact Nat.le_trans size (Nat.mul_le_mul_right _ (by omega))
  intro N F f M sep test
  have low := bottom k A N F f pick M sep
    (fun m pos cap => test m pos (Nat.lt_of_lt_of_le cap lo))
  exact Nat.le_trans low (Nat.mul_le_mul_right _ (by omega))

theorem all_bases (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b) :
    ∃ c, Split b c ∧ Admits b c ∧ Order u v b c := by
  obtain ⟨c,h,a⟩ := decompose (by omega : 0 < b)
  exact ⟨c,h,a,sharp g fail hb h a⟩

theorem bracket (large : 1 < D) (pos : 0 < X) : ∃ k, D^k ≤ X ∧ X ≤ D^(k+1) := by
  suffices aux : ∀ i, X < D^i → ∃ k, D^k ≤ X ∧ X ≤ D^(k+1) from
    aux X (Nat.lt_pow_self large)
  intro i
  induction i with
  | zero => simp;omega
  | succ i ih =>
    intro hi
    by_cases small : X < D^i
    · exact ih small
    exact ⟨i,by omega,by omega⟩

theorem Order.power (order : Order u v b c) (large : 1 < b^2*c)
    (ratio : (b*c)^q=(b^2*c)^p) : PowerLaw u v b p q := by
  obtain ⟨C,bounds⟩ := order
  let D := b^2*c
  let d := b*c
  refine ⟨C^q+D^p*C^q,?_⟩
  intro X A pos pick
  obtain ⟨k,lo,hi⟩ := bracket large pos
  obtain ⟨⟨N,size,reads⟩,lowerBound⟩ := bounds k X A lo hi pick
  have same (i : Nat) : (d^i)^q=(D^i)^p := by
    rw [← Nat.pow_mul,Nat.mul_comm i q,Nat.pow_mul,← Nat.pow_mul D,Nat.mul_comm i p,Nat.pow_mul D]
    exact congrArg (·^i) ratio
  constructor
  · refine ⟨N,?_,reads⟩
    have le := Nat.pow_le_pow_left size q
    change N^q ≤ (C*d^k)^q at le
    rw [Nat.mul_pow,same] at le
    exact Nat.le_trans le (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left lo p))
  intro N F f M sep test
  have low := Nat.pow_le_pow_left (lowerBound N F f M sep test) q
  change (d^k)^q ≤ (C*N)^q at low
  rw [same,Nat.mul_pow C N q] at low
  have cap := Nat.pow_le_pow_left hi p
  change X^p ≤ (D^(k+1))^p at cap
  rw [Nat.pow_succ',Nat.mul_pow] at cap
  have grow := Nat.mul_le_mul_left (D^p) low
  rw [← Nat.mul_assoc] at grow
  exact Nat.le_trans cap (Nat.le_trans grow (Nat.mul_le_mul_right _ (by omega)))

theorem smooth (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b)
    (h : ∃ r s : Nat, b=2^r*3^s) : PowerLaw u v b 1 2 := by
  obtain ⟨r,s,e⟩ := h
  have factors : Split b 1 := ⟨r,s,by simpa using e⟩
  have a : Admits b 1 := ⟨Nat.one_dvd _,by decide,by decide⟩
  apply (sharp g fail hb factors a).power
  · rw [Nat.mul_one]
    exact Nat.one_lt_pow (by decide) hb
  simp

theorem prime_to_six (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b)
    (h : Nat.Coprime 6 b) : PowerLaw u v b 2 3 := by
  have factors : Split b b := ⟨0,0,by simp⟩
  apply (sharp g fail hb factors (coprime h)).power
  · exact Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  rw [← Nat.pow_two,← Nat.pow_succ,← Nat.pow_mul,← Nat.pow_mul]

end IMark.Long.OffsetGrid.StateCost
