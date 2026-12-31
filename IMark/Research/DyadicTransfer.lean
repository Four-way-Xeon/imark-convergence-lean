import IMark.Research.Dyadic
import IMark.Research.DyadicLocal
import IMark.Research.Later14
import IMark.Research.Later23

/-!
# A dyadic interior theorem for both starred games

Take a losing heap outside the ordinary pair of residues modulo five.
Its normalized binary position has a limit set with nonempty interior.

Indeed, if the losing multiples of five have nowhere dense normalized
positions, an interval of ordinary words propagates to its triple.
An empty subinterval on the left rules out a run entering from the
boundary. The three local rows then exclude exceptional zeros, and
the recurrence restores every missing ordinary zero.
-/

namespace IMark.Dyadic

open Long

variable {u a b d t n : Nat} {P : Nat → Prop}

/-- Exact multiples of d with a marked quotient. -/
def Times (P : Nat → Prop) (d n : Nat) : Prop := d ∣ n ∧ P (n/d)

def Bad (u n : Nat) : Prop := ¬ Ordinary u n

theorem Gap.times (g : Gap P a b) (hd : 0 < d) : Gap (Times P d) (d*a) (d*b) := by
  obtain ⟨N,f⟩ := g
  refine ⟨N,?_⟩
  rintro k hk n lo hi ⟨div,hit⟩
  rw [Nat.mul_assoc,← Nat.mul_div_cancel' div] at lo
  rw [Nat.mul_assoc,← Nat.mul_div_cancel' div] at hi
  exact f k hk (n/d) (Nat.le_of_mul_le_mul_left lo hd) (Nat.le_of_mul_le_mul_left hi hd) hit

/-- Each dyadic row uses the same interval at a different exponent. -/
private theorem rows (g : Gap P a b) : ∃ T, ∀ t, T ≤ t → ∀ m,
    a*2^t+500 ≤ 5*m → 5*m+500 ≤ b*2^t → ∀ d n, Around m d n → ¬ P n := by
  obtain ⟨N,f⟩ := g
  refine ⟨N+2,?_⟩
  intro t ht m lo hi d n hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
  rw [Nat.pow_add, Nat.mul_comm (2^2), ← Nat.mul_assoc] at lo hi
  obtain ⟨e,hl,hh⟩ := hd
  rcases e with rfl | rfl | rfl
  · apply f (2+k) (by omega) n
    all_goals rw [Nat.pow_add,Nat.mul_comm (2^2),← Nat.mul_assoc]; omega
  · apply f (1+k) (by omega) n
    all_goals rw [Nat.pow_add,Nat.mul_comm (2^1),← Nat.mul_assoc]; omega
  · exact f k (by omega) n (by omega) (by omega)

private theorem thirds (g : Gap (Bad u) a b) : ∃ T, ∀ t, T ≤ t → ∀ m,
    3*a*2^t+500 ≤ 5*m → 5*m+500 ≤ 3*b*2^t → Thirds u m := by
  obtain ⟨T,r⟩ := rows (g.times (by decide : 0 < 3))
  exact ⟨T,fun t ht m lo hi d n h hd =>
    Classical.byContradiction fun no => r t ht m lo hi d n h ⟨hd,no⟩⟩

/-- The first losing centre in the central region would have an
earlier one, all the way back into a fixed empty subinterval. -/
private theorem center_gap (hu : u = 1 ∨ u = 2) (nd : ND (Center u))
    (ha : 0 < a) (g : Gap (Bad u) a b) : Gap (Center u) (3*a+1) (3*b-1) := by
  obtain ⟨T,r⟩ := thirds g
  obtain ⟨s,l,h,hl,lh,hh,N,f⟩ := nd (3*a) (3*a+1) (by omega) (by omega)
  refine ⟨T+s+N+1000,?_⟩
  intro t ht m lo hi
  obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
  have big : 1000 ≤ 2^k := Nat.le_trans (by omega) (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have pow : 2^t = 2^s*2^k := by rw [ek,Nat.pow_add]
  have lower := Nat.mul_le_mul_right (2^k) hl
  have upper := Nat.mul_le_mul_right (2^k) hh
  have width := Nat.mul_le_mul_right (2^k) lh
  rw [Nat.succ_mul, Nat.mul_assoc, ← pow] at lower
  rw [Nat.succ_mul, Nat.mul_assoc (3*a+1), ← pow] at upper
  rw [Nat.succ_mul] at width
  have size := Nat.lt_pow_self (n := t) (a := 2) (by decide)
  have sub : 0 < b := by
    by_cases e : b = 0
    · simp [e] at hi
      omega
    omega
  have top : (3*b-1)*2^t + 2^t = 3*b*2^t := by
    rw [← Nat.succ_mul,show (3*b-1).succ = 3*b by omega]
  have no (n : Nat) (left : l*2^k ≤ n) (right : n+500 ≤ 3*b*2^t) : ¬ Center u n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z
      by_cases early : n ≤ h*2^k
      · exact f k (by omega) n left early z
      obtain ⟨⟨p,rfl⟩,hit⟩ := z
      have prev := previous hu (by omega : 100 ≤ p) (r t (by omega) p (by omega) right) hit
      exact ih (5*p-5) (by omega) (by omega) (by omega) ⟨by omega,prev⟩
  exact no m (by omega) (by omega)

private theorem extra_gap (hu : u = 1 ∨ u = 2) (nd : ND (Center u))
    (ha : 0 < a) (hab : a+4 < b) (g : Gap (Bad u) a b) :
    Gap (Extra u) (3*a+2) (3*b-2) := by
  obtain ⟨T,r⟩ := thirds g
  obtain ⟨U,c⟩ := rows (center_gap hu nd ha g)
  refine ⟨T+U+1000,?_⟩
  intro t ht n lo hi
  have := Nat.lt_pow_self (n := t) (a := 2) (by decide)
  have le : (3*b-2)*2^t+2^t = (3*b-1)*2^t := by
    rw [← Nat.succ_mul,show (3*b-2).succ = 3*b-1 by omega]
  have top := Nat.mul_le_mul_right (2^t) (show 3*b-1 ≤ 3*b by omega)
  rw [Nat.succ_mul,Nat.succ_mul] at lo
  apply no_extra hu (by omega)
  intro m hm hm'
  refine ⟨r t (by omega) _ (by omega) (by omega),?_⟩
  apply c t (by omega)
  · rw [Nat.succ_mul]; omega
  · omega

private theorem ordinary_gap (hu : u = 1 ∨ u = 2)
    (localGap : Gap (Extra u) a b) (thirdGap : Gap (Times (Extra u) 3) a b) :
    Gap (Bad u) (a+1) (b-1) := by
  obtain ⟨N,f⟩ := localGap
  obtain ⟨M,g⟩ := thirdGap
  refine ⟨N+M+10,?_⟩
  intro t ht n lo hi h
  have := Nat.lt_pow_self (n := t) (a := 2) (by decide)
  rw [Nat.succ_mul] at lo
  have upper := Nat.le_trans hi (Nat.mul_le_mul_right (2^t) (show b-1 ≤ b by omega))
  apply h
  apply ordinary hu (by omega)
  · exact fun y hy hl => f t (by omega) _ (by omega) (by omega)
  · intro hd
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.pow_succ,← Nat.mul_assoc] at lo upper
      exact f t (by omega) _ (by omega) (by omega)
  · exact fun hd bad => g t (by omega) _ (by omega) upper ⟨hd,bad⟩

theorem transfer (hu : u = 1 ∨ u = 2) (nd : ND (Center u)) : Transfer (Bad u) := by
  intro a b ha hab g
  have e := extra_gap hu nd ha hab g
  have t := g.times (by decide : 0 < 3)
  have s : Gap (Times (Extra u) 3) (3*a+2) (3*b-2) := by
    apply (t.inside (by omega : 3*a ≤ 3*a+2) (by omega : 3*b-2 ≤ 3*b)).subset
    rintro n ⟨hd,⟨z,x,y⟩⟩
    exact ⟨hd,fun o => (o.mp z).elim x y⟩
  exact ordinary_gap hu e s

private theorem later (hu : u = 1 ∨ u = 2) (N : Nat) : ∃ m, N ≤ m ∧ Bad u m := by
  rcases hu with rfl | rfl
  · obtain ⟨m,lo,_,z,e⟩ := Later14.interval (N := N+73) (by omega)
    exact ⟨m,by omega,fun o => by have := o.mp z; omega⟩
  · obtain ⟨m,lo,_,z,e⟩ := Later23.interval (N := N+65) (by omega)
    exact ⟨m,by omega,fun o => by have := o.mp z; omega⟩

/-- A gap anywhere in the deviations forces interior for the losing
multiples of five. Equivalently, if those centres are nowhere dense,
deviations hit every open interval at arbitrarily large binary scales. -/
theorem center_interior_of_gap (hu : u = 1 ∨ u = 2) (ha : 0 < a) (hab : a < b)
    (g : Gap (Bad u) a b) : Interior (Center u) := by
  apply interior_iff.mpr
  intro nd
  obtain ⟨N,empty⟩ := finite_of_gap (transfer hu nd) ha hab g
  obtain ⟨m,hm,z⟩ := later hu N
  exact empty m hm z

/-- Unconditionally, some interval has exceptional losing heaps in
every subinterval at arbitrarily large binary scales. -/
theorem extra_interior (hu : u = 1 ∨ u = 2) : Interior (Extra u) := by
  apply interior_iff.mpr
  intro nd
  have ndc : ND (Center u) := nd.subset fun _ h =>
    ⟨h.2,by have := h.1; omega,by have := h.1; omega⟩
  obtain ⟨_,a,b,ha,hab,_,g⟩ := nd 1 2 (by decide) (by decide)
  obtain ⟨r,l,h,hl,lh,hh,f⟩ := nd (3*a) (3*b) (by omega) (by omega)
  have t := ((g.times (by decide : 0 < 3)).shift r).inside (Nat.le_of_lt hl) (Nat.le_of_lt hh)
  have bad := ordinary_gap hu (f.shift 2) (t.shift 2)
  exact (interior_iff.mp (center_interior_of_gap hu (by omega) (by omega) bad)) ndc

end IMark.Dyadic
