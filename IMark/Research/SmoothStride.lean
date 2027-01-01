import IMark.Research.SmoothAutomatic

/-!
# A common stride for aligned block tests

For a predicate recognized by a finite digit automaton there is a
positive exponent e such that, in base B = b^e, the following tests give
the same answers at width B and at every width B^k with k positive.

* Is the outcome at the block centre positive?
* Do two aligned blocks have the same word? If one of the prefixes is
  the empty prefix, leave the centre out of this comparison.

No assumption is made on the automaton at leading zeroes.
-/

namespace IMark.Long.SmoothPrefix

open Complexity

variable {b N x y k i j : Nat} {f : Nat → Nat} {P : Nat → Prop}

/-- A comparison of aligned blocks. The prefix on the right may be zero. -/
def Match (P : Nat → Prop) (W x y : Nat) :=
  ∀ t, t < W → (0 < y ∨ 0 < t) → (P (W*x+t) ↔ P (W*y+t))

/-- Every positive power of B gives the same two tests as B itself. -/
def Stride (P : Nat → Prop) (B : Nat) :=
  ∀ k, 0 < k → ∀ x, (P (B^k*x) ↔ P (B*x)) ∧
    (0 < x → ∀ y, Match P (B^k) x y ↔ Match P B x y)

namespace Stride

/-- Row zero stores the centre test. The other rows store block comparisons. -/
private def table (P : Nat → Prop) (b k x y : Nat) :=
  if x = 0 then P (b^k*y) else Match P (b^k) x y

private theorem split (hb : 1 < b) :
    Match P (b^(k+1)) x y ↔ ∀ d, d < b → Match P (b^k) (b*x+d) (b*y+d) := by
  have pos : 0 < b^k := Nat.pow_pos (by omega)
  have arith (x d s : Nat) : b^k*(b*x+d)+s = b^(k+1)*x+(b^k*d+s) := by
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  constructor
  · intro h d hd t ht nn
    rw [arith,arith]
    apply h
    · rw [Nat.pow_succ,Nat.add_comm]
      exact pair_lt ht hd
    · by_cases z : y = 0
      · subst y
        simp only [Nat.mul_zero,Nat.zero_add] at nn
        rcases nn with h|h
        · exact .inr (Nat.add_pos_left (Nat.mul_pos pos h) _)
        exact .inr (by omega)
      exact .inl (by omega)
  · intro h t ht nn
    rw [Nat.pow_succ,Nat.mul_comm] at ht
    have d : t/b^k < b := (Nat.div_lt_iff_lt_mul pos).mpr ht
    have e : 0 < b*y+t/b^k ∨ 0 < t%b^k := by
      by_cases z : t/b^k = 0
      · have := Nat.div_add_mod t (b^k)
        rw [z,Nat.mul_zero] at this
        rcases nn with hn|hn
        · exact .inl (Nat.add_pos_left (Nat.mul_pos (by omega) hn) _)
        exact .inr (by omega)
      exact .inl (Nat.add_pos_right _ (Nat.pos_of_ne_zero z))
    have r := h _ d _ (Nat.mod_lt _ pos) e
    rwa [arith,arith,Nat.div_add_mod] at r

private theorem advance (hb : 1 < b)
    (eq : ∀ x y, table P b i x y ↔ table P b j x y) (x y : Nat) :
    table P b (i+1) x y ↔ table P b (j+1) x y := by
  by_cases hx : x = 0
  · subst x
    simpa only [table,ite_true,Nat.pow_succ,Nat.mul_assoc] using eq 0 (b*y)
  simp only [table,ite_eq_right hx,split hb]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  have p := Nat.add_pos_left (Nat.mul_pos (show 0 < b by omega) (show 0 < x by omega)) d
  simpa only [table,ite_eq_right (Nat.ne_of_gt p)] using eq (b*x+d) (b*y+d)

private def tag (M : DigitMachine b N f) (x : Nat) :=
  if x = 0 then 0 else (M.state x).val+1

private theorem small (M : DigitMachine b N f) (x : Nat) : tag M x < N+1 := by
  have := (M.state x).isLt
  unfold tag
  split <;> omega

private theorem congruence (M : DigitMachine b N f) (hb : 1 < b)
    (reads : ∀ n, P n ↔ f n = 0) {x' y' : Nat}
    (hx : tag M x = tag M x') (hy : tag M y = tag M y') :
    table P b k x y ↔ table P b k x' y' := by
  have agreement (a c : Nat) (h : tag M a = tag M c) :
      (a = 0 ↔ c = 0) ∧ ∀ t, t < b^k → (P (b^k*a+t) ↔ P (b^k*c+t)) := by
    unfold tag at h
    split at h <;> split at h
    · simp_all only [iff_self,implies_true,and_self]
    · omega
    · omega
    refine ⟨by omega,?_⟩
    intro t ht
    rw [reads,reads,M.aligned_blocks (x := a) (y := c) hb (by omega) (by omega) (Fin.ext (by omega)) ht]
  obtain ⟨x0,a⟩ := agreement x x' hx
  obtain ⟨y0,c⟩ := agreement y y' hy
  have yp : 0 < y ↔ 0 < y' := by omega
  simp only [table,x0]
  split
  · exact c 0 (Nat.pow_pos (by omega))
  unfold Match
  simp only [yp]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [a t ht,c t ht]

private theorem repeated (M : DigitMachine b N f) (hb : 1 < b)
    (reads : ∀ n, P n ↔ f n = 0) :
    ∃ i j, i < j ∧ ∀ x y, table P b i x y ↔ table P b j x y := by
  let F := fun k z => ∃ x y, tag M x + (N+1)*tag M y = z ∧ table P b k x y
  obtain ⟨S,big,eq⟩ := thin F ((N+1)*(N+1))
  obtain ⟨i,_,si⟩ := big 1
  obtain ⟨j,hi,sj⟩ := big (i+1)
  refine ⟨i,j,hi,?_⟩
  intro x y
  have test (k : Nat) : F k (tag M x + (N+1)*tag M y) ↔ table P b k x y := by
    refine ⟨?_,fun h => ⟨x,y,rfl,h⟩⟩
    rintro ⟨a,c,he,h⟩
    obtain ⟨p,q⟩ := pair_unique (small M a) (small M x) he
    exact (congruence M hb reads p q).mp h
  exact (test i).symm.trans ((eq _ _ si sj _ (pair_lt (small M x) (small M y))).trans (test j))

theorem exists_power (M : DigitMachine b N f) (hb : 1 < b)
    (reads : ∀ n, P n ↔ f n = 0) :
    ∃ e, 0 < e ∧ Stride P (b^e) := by
  obtain ⟨i,j,lt,same⟩ := repeated M hb reads
  let r := j-i
  let e := r*(i+1)
  have pr : 0 < r := by omega
  have pe : 0 < e := Nat.mul_pos pr (Nat.succ_pos _)
  have far : i ≤ e := Nat.le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_left _ pr)
  have step (n : Nat) (hn : i ≤ n) : ∀ x y, table P b n x y ↔ table P b (n+r) x y := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero => rwa [Nat.add_zero,show i+r = j by omega]
    | succ m ih =>
      rw [show i+(m+1) = i+m+1 by omega,show i+m+1+r = i+m+r+1 by omega]
      exact advance hb ih
  have loop (n : Nat) : ∀ x y, table P b e x y ↔ table P b (e+r*n) x y := by
    induction n with
    | zero => exact fun _ _ => Iff.rfl
    | succ n ih =>
      intro x y
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (ih x y).trans (step _ (by omega) x y)
  refine ⟨e,pe,?_⟩
  rintro (_|k) hk x
  · omega
  rw [← Nat.pow_mul,Nat.mul_succ,Nat.add_comm (e*k)]
  have eq (a c : Nat) : table P b (e+e*k) a c ↔ table P b e a c := by
    have m := (loop ((i+1)*k) a c).symm
    rwa [← Nat.mul_assoc] at m
  refine ⟨eq 0 x,?_⟩
  intro hx y
  simpa only [table,ite_eq_right (Nat.ne_of_gt hx)] using eq x y

end Stride

end IMark.Long.SmoothPrefix
