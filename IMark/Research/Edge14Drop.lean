import IMark.Research.Edge14Tower

/-!
# Unique optimal exact losing quotient for a steep drop in game one

A drop at n is paid for by an exact losing quotient m with
n = 2^a 3^b m. Two different entries can have the same cost only
if their quotients are 3x and 2x. At high relative weight, the
signal at 3x descends to x, while the signal at 2x forbids it.

This gives uniqueness of the triple (a,b,m). It also bounds the
dyadic valuation of n relative to a, and forces a whole tower of
alternation at the optimal quotient.
-/

namespace IMark.Long.Edge14

open OffsetGrid Multiples

variable {n m x a b c d i j k : Nat}

abbrev Q (n : Nat) := weight 1 4 n+1

def Steep (n : Nat) := 250*Q n < W n+2

structure Entry (n a b m : Nat) : Prop where
  atPoint : n = 2^a*(3^b*m)
  zero : Z m
  cost : 2*weight 1 4 n+2 = 2^a+2^a*3^b

theorem entry (hn : 5 ≤ n) (drop : weight 1 4 n ≤ W n) :
    ∃ a b m, Entry n a b m := by
  obtain ⟨a,b,m,e,z,c⟩ := jump (u := 1) (v := 4) hn (Nat.lt_succ_of_le drop)
  exact ⟨a,b,m,e,z,c⟩

theorem Steep.entry (h : Steep n) : ∃ a b m, Entry n a b m := by
  unfold Steep Q at h
  have sz := large (n := n) (by omega)
  exact Edge14.entry (by omega) (by omega)

theorem Entry.price (e : Entry n a b m) : 2*Q n = 2^a*(1+3^b) := by
  unfold Q
  rw [Nat.mul_add,Nat.mul_one,e.cost,Nat.mul_add,Nat.mul_one]

theorem Entry.high (e : Entry n a b m) (hw : 250*3^k*Q n < W n+2) :
    125*3^k < W m+2 := by
  have up := smooth_le m a b
  rw [← e.atPoint,← Nat.mul_assoc] at up
  have scale : 2^a*3^b ≤ 2*Q n := by
    rw [e.price]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  apply Nat.lt_of_mul_lt_mul_left (a := 2^a*3^b)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ scale)
  rw [show 2*Q n*(125*3^k) = 250*3^k*Q n by
    rw [show (250 : Nat) = 2*125 by decide]; ac_rfl]
  exact Nat.lt_of_lt_of_le hw up

theorem Entry.tower (e : Entry n a b m) (hw : 250*3^k*Q n < W n+2) :
    ¬8 ∣ m ∧ 3^(k+1) ∣ m ∧ Signal (m/3^(k+1)) :=
  Edge14.tower e.zero (e.high hw)

theorem Entry.binary (e : Entry n a b m) (hw : 250*3^k*Q n < W n+2) (le : j ≤ k) :
    weight 1 4 (m/3^j) = j%2 :=
  Edge14.binary e.zero (e.high hw) le

theorem Entry.location (e : Entry n a b m) (hw : 250*3^k*Q n < W n+2) :
    2^a*3^(b+k+1) ∣ n ∧ ¬ 2^(a+3) ∣ n := by
  obtain ⟨off,dv,_⟩ := e.tower hw
  rw [e.atPoint,Nat.add_assoc b k 1,Nat.pow_add 3,Nat.pow_add 2]
  refine ⟨Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ dv),fun bad => off ?_⟩
  exact ((by decide : Nat.Coprime 8 3).pow_right b).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2)) bad)

private theorem small_mod (b : Nat) : 3^b%8=1 ∨ 3^b%8=3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    omega

theorem Entry.dyadic (e : Entry n a b m) : 2^a ∣ Q n ∧ ¬ 2^(a+2) ∣ Q n := by
  have par : 3^b%2=1 := by rw [Nat.pow_mod];simp
  have dvd : 2 ∣ 1+3^b := by omega
  obtain ⟨y,eq⟩ := dvd
  have price := e.price
  rw [eq,Nat.mul_left_comm] at price
  have pay := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) price
  rw [pay,Nat.pow_add,Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 2))]
  have := small_mod b
  exact ⟨Nat.dvd_mul_right _ _,by omega⟩

private theorem collision (h : 2^a*(1+3^b) = 2^c*(1+3^d)) (less : c < a) :
    a = c+1 ∧ b = 0 ∧ d = 1 := by
  have aa : a = c+(a-c) := by omega
  rw [aa,Nat.pow_add,Nat.mul_assoc] at h
  have cost := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h
  have one : a-c = 1 := by
    by_cases lo : 2 ≤ a-c
    · have two : 2 ∣ 1+3^b := by
        have par : 3^b%2=1 := by rw [Nat.pow_mod];simp
        omega
      have eight : 8 ∣ 1+3^d := cost ▸ Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 lo) two
      have := small_mod d
      omega
    omega
  rw [one,Nat.pow_one] at cost
  have bd : b=0 := by
    cases b with
    | zero => rfl
    | succ b =>
      cases d with
      | zero => rw [Nat.pow_zero] at cost;have := Nat.pow_pos (n := b+1) (by decide : 0 < 3);omega
      | succ d => rw [Nat.pow_succ,Nat.pow_succ] at cost;omega
  rw [bd,Nat.pow_zero] at cost
  exact ⟨by omega,bd,(Nat.pow_right_inj (by decide : 1 < 3)).mp (by omega)⟩

theorem Entry.signal (e : Entry n a b m) (h : Steep n) : Signal m ∧ 124 ≤ W m := by
  have le := enough (e.high (k := 0) (by simpa [Steep] using h))
  exact ⟨Edge14.signal le e.zero,le⟩

private theorem no_collision (h : Steep n) (e : Entry n a b m) (f : Entry n c d x)
    (less : c < a) : False := by
  obtain ⟨rfl,rfl,rfl⟩ := collision (e.price.symm.trans f.price) less
  have eq := e.atPoint.symm.trans f.atPoint
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_zero,Nat.one_mul,Nat.pow_one] at eq
  have align := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  obtain ⟨p,hi⟩ := e.signal h
  obtain ⟨q,hj⟩ := f.signal h
  have right : x = 2*(m/3) := by omega
  rw [right] at q hj
  exact q.separate hj (p.third hi).2

/-- All optimal exact entries agree, including the number of
thirds. There is no assumption about which division is tried first. -/
theorem Entry.unique (e : Entry n a b m) (f : Entry n c d x) (h : Steep n) :
    a=c ∧ b=d ∧ m=x := by
  have le := Nat.le_of_not_gt (no_collision h e f)
  have ge := Nat.le_of_not_gt (no_collision h f e)
  have eq : a=c := by omega
  subst c
  have pay := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    (e.price.symm.trans f.price)
  have eq : b=d := (Nat.pow_right_inj (by decide : 1 < 3)).mp (by omega)
  subst d
  have orig := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    (e.atPoint.symm.trans f.atPoint)
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) orig⟩

end IMark.Long.Edge14
