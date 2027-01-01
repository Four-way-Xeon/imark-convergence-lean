import IMark.Research.RayTight

/-!
# Starting transport at a chosen dyadic exponent

An initial losing multiple of five is valid at every index of the
score table. Starting at index 6 or 7 reduces the displacement measured
at that heap. It also permits matching two initial multipliers while
keeping the final dyadic exponent in the original eight-element range.
-/

namespace IMark.Long.Front.Config

variable {g : Config} {x i n E z u e : Nat}

/-- At clock e the current weighted heap plus its reserve is contained
in the expanding interval around the original weighted heap. -/
private structure Reach (l : Ledger g) (X E z u e : Nat) : Prop where
  valid : g.Valid z u
  ready : l.floor (g.score u (z%30)) ≤ 2^u*z
  paid : g.score u (z%30) ≤ 8*e
  upper : 3^9*(2^u*z+l.error (g.score u (z%30))) ≤ 3^e*(X+E)
  lower : 3^e*X+3^9*l.error (g.score u (z%30)) ≤ 3^9*(2^u*z)+3^e*E

private theorem reserve {X E p y C R S t s q : Nat}
    (hl : 3^9*(p+R) ≤ t*(X+E)) (hr : t*X+3^9*R ≤ 3^9*p+t*E)
    (hs : 27*s = q*t) (hp : 27*S+C ≤ q*R)
    (ha : 27*y ≤ q*p+C) (hb : q*p ≤ 27*y+C) :
    3^9*(y+S) ≤ s*(X+E) ∧ s*X+3^9*S ≤ 3^9*y+s*E := by
  have a := Nat.mul_le_mul_left q hl
  have b := Nat.mul_le_mul_left q hr
  rw [Nat.mul_left_comm q (3^9),Nat.mul_add q p,← Nat.mul_assoc q t,← hs] at a
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q (3^9),
    Nat.mul_left_comm q (3^9),← Nat.mul_assoc q t X,← Nat.mul_assoc q t E,← hs] at b
  simp only [Nat.mul_assoc] at a b
  omega

variable {l : Ledger g} {X : Nat}

private theorem Reach.step (jump : g.Jump) (fixed : g.Fixed)
    (h : Reach l X E z u e) (big : 1940315 ≤ n) (low : z < n) :
    ∃ y v j, Reach l X E y v j ∧ y < 3457*n ∧
      8*e+g.score v (y%30)+1 ≤ 8*j+g.score u (z%30) := by
  have lane := h.valid
  have guard := l.guard u (z%30) lane.2.1 (by omega) lane.2.2
  have min := Nat.le_of_mul_le_mul_left (Nat.le_trans guard h.ready)
    (Nat.pow_pos (by decide : 0 < 2))
  obtain ⟨y,v,w,hy,hw,hs,ht,ht'⟩ := scaled_step jump fixed z u min lane
  obtain ⟨pf,pe⟩ := l.pay u (z%30) _ w lane.2.1 (by omega) lane.2.2 hy.2.2 hw hs
  have cost := h.paid
  have eq : 27 * 3^(e+w-3) = 3^w * 3^e := by
    rw [show 27=3^3 by decide,← Nat.pow_add,← Nat.pow_add]
    congr 1
    omega
  rw [Nat.add_assoc] at ht pe
  obtain ⟨upper,lower⟩ := reserve h.upper h.lower eq pe ht (by omega)
  have next := Nat.mul_le_mul_left (3^w) h.ready
  refine ⟨y,v,e+w-3,⟨hy,by omega,by omega,upper,lower⟩,?_,by omega⟩
  have lim : 2^u ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) lane.2.1
  have growth : 3^w ≤ 729 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  have room := Nat.mul_le_mul growth (Nat.mul_le_mul_right z lim)
  have slack := Nat.mul_le_mul growth (Nat.mul_le_mul_right 540 lim)
  have := Nat.le_mul_of_pos_left y (Nat.pow_pos (n := v) (by decide : 0 < 2))
  omega

private theorem Reach.arrive (jump : g.Jump) (fixed : g.Fixed)
    (big : 1940315 ≤ n) (pos : E < X) (k : Nat)
    (h : Reach l X E z u e) (hi : z < 3457*n)
    (time : 8*(3^9*(128*n))+g.score u (z%30) ≤ 8*e+k) :
    ∃ y v j, Reach l X E y v j ∧ n ≤ y ∧ y < 3457*n := by
  induction k generalizing z u e with
  | zero =>
    have spent := h.lower
    have costly := Nat.mul_le_mul_left (3^e) pos
    rw [Nat.mul_succ] at costly
    have bound := Nat.mul_le_mul_right z
      (Nat.pow_le_pow_right (by decide : 0 < 2) h.valid.2.1)
    have : e < 3^e := Nat.lt_pow_self (by decide)
    exact ⟨z,u,e,h,by omega,hi⟩
  | succ k ih =>
    by_cases ok : n ≤ z
    · exact ⟨z,u,e,h,ok,hi⟩
    obtain ⟨y,v,j,r,b,_⟩ := h.step jump fixed big (by omega)
    exact ih r b (by omega)

/-- Transport from a nonzero row of the score table. -/
theorem Ledger.from_lane (l : Ledger g) (jump : g.Jump) (fixed : g.Fixed)
    (valid : g.Valid x i) (size : l.floor (g.score i (x%30)) ≤ 2^i*x)
    (error : l.error (g.score i (x%30)) ≤ E) (pos : E < 2^i*x)
    (large : 1940315 ≤ n) (late : 2^i*x ≤ n) :
    ∃ y v j, n ≤ y ∧ y < 3457*n ∧ g.Extra y ∧ v ≤ 7 ∧
      2^v*y ≤ 3^j*(2^i*x+E) ∧ 3^j*(2^i*x) ≤ 2^v*y+3^j*E := by
  have rank := valid.2.2
  have start : Reach l (2^i*x) E x i 9 :=
    ⟨valid,size,by omega,by omega,by omega⟩
  have first := Nat.le_mul_of_pos_left x (Nat.pow_pos (n := i) (by decide : 0 < 2))
  obtain ⟨y,v,e,last,lo,hi⟩ := start.arrive jump fixed large pos (8*(3^9*(128*n)))
    (by omega) (by omega)
  have endpt := Nat.le_mul_of_pos_left y (Nat.pow_pos (n := v) (by decide : 0 < 2))
  have l₁ := last.upper
  have l₂ := last.lower
  have ok : 9 ≤ e := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_right (2^i*x+E)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : e ≤ 8))
    omega
  refine ⟨y,v,e-9,lo,hi,last.valid.1,last.valid.2.1,?_⟩
  have eq : 3^e = 3^9 * 3^(e-9) := by rw [← Nat.pow_add,Nat.add_sub_of_le ok]
  rw [eq,Nat.mul_assoc] at l₁
  rw [eq,Nat.mul_assoc,Nat.mul_assoc] at l₂
  omega

end IMark.Long.Front.Config

namespace IMark.Long.OutcomeLoss.Weighted

open Rank Front

variable {u v i x n : Nat}

def minimum (u i : Nat) :=
  if u=1 then (if i=6 then 327473 else 165473)
  else (if i=6 then 110315 else 55158)

def error (u i : Nat) :=
  if u=1 then (if i=6 then 18978 else 13115)
  else (if i=6 then 11311 else 5656)

def ValidStart (g : Config) (l : g.Ledger) (i r : Nat) : Prop :=
  g.score i r ≤ 72 ∧ l.floor (g.score i r) ≤ 2^i*minimum g.u i ∧
    l.error (g.score i r) ≤ 2^i*error g.u i

instance {g : Config} {l : g.Ledger} {i r : Nat} : Decidable (ValidStart g l i r) := by
  unfold ValidStart
  infer_instance

private theorem starts14 : ∀ i : Fin 8, 6 ≤ i.val →
    ∀ r : Fin 30, 5 ∣ r.val → ValidStart Front14.config Front14.ledger i r := by
  decide +kernel

private theorem starts23 : ∀ i : Fin 8, 6 ≤ i.val →
    ∀ r : Fin 30, 5 ∣ r.val → ValidStart Front23.config Front23.ledger i r := by
  decide +kernel

private theorem run {g : Config} (l : g.Ledger) (jump : g.Jump) (fixed : g.Fixed)
    (starts : ∀ j : Fin 8, 6 ≤ j.val → ∀ r : Fin 30, 5 ∣ r.val → ValidStart g l j r)
    (lane : i=6 ∨ i=7) (base : minimum g.u i ≤ x) (hit : g.Extra x) (multiple : 5 ∣ x)
    (late : 2^i*x ≤ n) :
    ∃ y w j, n ≤ y ∧ y < 3457*n ∧ g.Extra y ∧ w ≤ 7 ∧
      2^w*y ≤ 3^j*(2^i*(x+error g.u i)) ∧
      3^j*(2^i*x) ≤ 2^w*y+3^j*(2^i*error g.u i) := by
  obtain ⟨score,size,fee⟩ := starts ⟨i,by omega⟩ (by dsimp; omega) ⟨x%30,by omega⟩ (by dsimp; omega)
  have limits : 55158 ≤ x ∧ error g.u i < x := by
    unfold minimum at base
    unfold error
    split at base <;> split at base <;> split <;> omega
  have cap := Nat.mul_le_mul_left (2^i) base
  have small : 1940315 ≤ n := by
    rcases lane with rfl|rfl <;> omega
  rw [show 2^i*(x+error g.u i) = 2^i*x+2^i*error g.u i by rw [Nat.mul_add]]
  exact l.from_lane jump fixed ⟨hit,by omega,score⟩ (Nat.le_trans size cap) fee
    (Nat.mul_lt_mul_of_pos_left limits.2 (Nat.pow_pos (by decide))) small late

/-- The displacement is measured in units of x. All six multiples of
five modulo thirty can use either starting exponent. -/
theorem transport (g : Star u v) (lane : i=6 ∨ i=7)
    (base : minimum u i ≤ x) (hit : value u v x = 0) (multiple : 5 ∣ x)
    (late : 2^i*x ≤ n) :
    ∃ y w j, n ≤ y ∧ y < 3457*n ∧ extra u v y ∧ w ≤ 7 ∧
      2^w*y ≤ 3^j*(2^i*(x+error u i)) ∧ 3^j*(2^i*x) ≤ 2^w*y+3^j*(2^i*error u i) := by
  have mark : extra u v x := by
    obtain ⟨m,rfl⟩ := multiple
    exact of_center g m hit
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact run Front14.ledger Front14.jump Front14.fixed starts14 lane base mark multiple late
  exact run Front23.ledger Front23.jump Front23.fixed starts23 lane base mark multiple late

end IMark.Long.OutcomeLoss.Weighted
