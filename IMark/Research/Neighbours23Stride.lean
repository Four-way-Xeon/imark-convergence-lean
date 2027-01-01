import IMark.Research.SmoothStride
import IMark.Research.Neighbours23AutoReturn

/-!
# Returns at every power of one common base

Under the deep right patch and finite automaton hypotheses, there is
a power B of the given digit base that works for all smooth rectangles.
At a suitable shift x the positive opening is copied after B^k*x
for all k, simultaneously at the specified smooth multiples. The
centres keep their own outcomes as k varies. Either outcome at x can
be prescribed, and the gap between suitable shifts grows at most
linearly in the initial word length.
-/

namespace IMark.Long.Neighbours23

open Complexity GrowthSquare SmoothPrefix

variable {b B x y N h k : Nat} {f : Nat → Nat}

/-- Each centre retains its own outcome. Only strictly positive
offsets copy the opening. -/
def Tower (B x h : Nat) := ∀ k,
  Copies (B^k*x) h (B^(k+1)) ∧
    ∀ i j, i ≤ h → j ≤ h → (Z (place (B^k*x) i j) ↔ Z (place x i j))

theorem Tower.centre (t : Tower B x h) (k : Nat) : Z (B^k*x) ↔ Z x := by
  simpa [place] using (t k).2 0 0 (Nat.zero_le _) (Nat.zero_le _)

theorem Tower.returns (t : Tower B x h) (hb : 1 < B) {i j : Nat}
    (hi : i ≤ h) (hj : j ≤ h) : Return B (place x i j) := by
  intro k
  rw [show B^k*place x i j = place (B^k*x) i j by unfold place; ac_rfl]
  exact ((t k).1 i j hi hj).trim (Nat.pow_le_pow_right (by omega) (by omega))

private theorem opening_iff :
    Match Z B x 0 ↔ Same (B*x) 0 B := by
  constructor
  · intro eq t ht lt
    simpa using eq t lt (.inr ht)
  intro eq t lt ht
  simpa using eq t (by omega) lt

theorem tower_of_stride (good : Stride Z B) (hx : 0 < x)
    (hd : B ∣ x) (cp : Copies x h B) : Tower B x h := by
  obtain ⟨y,rfl⟩ := hd
  have hy : 0 < y := Nat.pos_of_mul_pos_left hx
  intro k
  have eq (i j : Nat) : place (B^k*(B*y)) i j = B^(k+1)*place y i j := by
    unfold place
    rw [Nat.pow_succ]
    ac_rfl
  have start (i j : Nat) : place (B*y) i j = B*place y i j := by
    unfold place
    ac_rfl
  constructor
  · intro i j hi hj
    rw [eq,← opening_iff]
    apply ((good (k+1) (by omega) (place y i j)).2 (GrowthSquare.pos hy _ _) 0).mpr
    rw [opening_iff,← start]
    exact cp _ _ hi hj
  · intro i j _ _
    rw [eq,start]
    exact (good _ (by omega) _).1

private theorem find_centres (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b)
    (e h : Nat) (r : Bool) :
    ∃ C, 0 < C ∧ ∀ A, ∃ x, A < x ∧ x ≤ A+C ∧ b^e ∣ x ∧
      (Z x ↔ r = true) ∧ Copies x h (b^e) := by
  have pos : 0 < b^e := Nat.pow_pos (by omega)
  obtain ⟨x,hx,div,z,cp⟩ := deep.multiples r pos 0 h (b^e)
  let s := b^e+6^h*x+1
  obtain ⟨C,get⟩ := deep.bounded_returns M reads hb h
  refine ⟨x+C*b^(e+s),by omega,?_⟩
  intro A
  obtain ⟨y,lo,hi,d,c⟩ := get (e+s) A
  have divides : b^e ∣ b^(e+s) := by rw [Nat.pow_add]; exact Nat.dvd_mul_right _ _
  have full : Copies y h s := c.trim (Nat.le_trans (by omega : s ≤ e+s)
    (Nat.le_of_lt (Nat.lt_pow_self hb)))
  exact ⟨x+y,by omega,by omega,Nat.dvd_add div (Nat.dvd_trans divides d),
    (full.preserve hx).trans z,cp.add full⟩

/-- A common exponent for all rectangle sizes and both outcomes, even
when the original base has prime divisors other than two and three. -/
theorem Deep.towers (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) :
    ∃ e, 0 < e ∧ ∀ h (r : Bool), ∃ C, 0 < C ∧ ∀ A, ∃ x,
      A < x ∧ x ≤ A+C ∧ (Z x ↔ r = true) ∧ Tower (b^e) x h := by
  obtain ⟨e,he,test⟩ := Stride.exists_power M hb reads
  refine ⟨e,he,?_⟩
  intro h r
  obtain ⟨C,pos,get⟩ := find_centres deep M reads hb e h r
  refine ⟨C,pos,?_⟩
  intro A
  obtain ⟨x,lo,hi,hd,z,cp⟩ := get A
  exact ⟨x,lo,hi,z,tower_of_stride test (by omega) hd cp⟩

/-- For every starting scale s the first centre is divisible by B^s,
lies in a gap of length C*B^s and has prescribed outcome. The same
centre works for the whole infinite family of subsequent scales k. -/
theorem Deep.towers_linear (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) :
    ∃ e, 0 < e ∧ ∀ h (r : Bool), ∃ C, 0 < C ∧ ∀ s A, ∃ x,
      A < x ∧ x ≤ A+C*(b^e)^s ∧ (b^e)^s ∣ x ∧
      ∀ k, (Z ((b^e)^k*x) ↔ r = true) ∧
        Copies ((b^e)^k*x) h ((b^e)^(k+s+1)) := by
  obtain ⟨e,he,get⟩ := deep.towers M reads hb
  refine ⟨e,he,?_⟩
  intro h r
  obtain ⟨C,pos,hit⟩ := get h r
  refine ⟨C,pos,?_⟩
  intro s A
  let W := (b^e)^s
  have pw : 0 < W := Nat.pow_pos (Nat.pow_pos (by omega))
  obtain ⟨y,lo,hi,z,t⟩ := hit (A/W)
  refine ⟨W*y,by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pw).mp lo,?_,Nat.dvd_mul_right _ _,?_⟩
  · have a := Nat.mul_le_mul_left W hi
    rw [Nat.mul_add,Nat.mul_comm W C] at a
    have d := Nat.mul_div_le A W
    change W*y ≤ A+C*W
    omega
  · intro k
    rw [show (b^e)^k*(W*y) = (b^e)^(k+s)*y by rw [Nat.pow_add,Nat.mul_assoc]]
    exact ⟨(t.centre _).trans z,(t _).1⟩

end IMark.Long.Neighbours23
