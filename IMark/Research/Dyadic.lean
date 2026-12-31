import IMark.Research.PhaseScale

/-!
# Dyadic gaps propagated by tripling

The local rule may consume three units at each end after tripling.
Keeping a margin of two before each step absorbs that loss. Two
nearby smooth factors then give a finite cover of one octave.
-/

namespace IMark.Dyadic

variable {P Q : Nat → Prop} {a b l h : Nat}

/-- Empty at all sufficiently large binary scales. -/
def Gap (P : Nat → Prop) (a b : Nat) : Prop :=
  ∃ N, ∀ k, N ≤ k → ∀ m, a*2^k ≤ m → m ≤ b*2^k → ¬ P m

/-- Every open interval in positive coordinates contains a binary gap. -/
def ND (P : Nat → Prop) : Prop :=
  ∀ a b : Nat, 0 < a → a < b → ∃ r l h : Nat,
    a*2^r < l ∧ l < h ∧ h < b*2^r ∧ Gap P l h

/-- In some interval every smaller open interval has hits at arbitrarily
large binary scales. -/
def Interior (P : Nat → Prop) : Prop :=
  ∃ a b : Nat, 0 < a ∧ a < b ∧ ∀ r l h : Nat,
    a*2^r < l → l < h → h < b*2^r →
      ∀ N, ∃ k, N ≤ k ∧ ∃ m, l*2^k ≤ m ∧ m ≤ h*2^k ∧ P m

theorem interior_iff : Interior P ↔ ¬ ND P := by
  constructor
  · rintro ⟨a,b,ha,hab,hit⟩ nd
    obtain ⟨r,l,h,hl,lh,hr,N,miss⟩ := nd a b ha hab
    obtain ⟨k,hk,m,hm,hm',p⟩ := hit r l h hl lh hr N
    exact miss k hk m hm hm' p
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a b ha hab
    apply Classical.byContradiction
    intro full
    apply no
    refine ⟨a,b,ha,hab,?_⟩
    intro r l t hl lt ht N
    apply Classical.byContradiction
    intro miss
    apply full
    refine ⟨r,l,t,hl,lt,ht,N,?_⟩
    exact fun k hk m lo hi p => miss ⟨k,hk,m,lo,hi,p⟩

theorem Gap.inside (g : Gap P a b) (hl : a ≤ l) (hh : h ≤ b) : Gap P l h := by
  obtain ⟨N,f⟩ := g
  exact ⟨N,fun k hk m lo hi => f k hk m
    (Nat.le_trans (Nat.mul_le_mul_right _ hl) lo)
    (Nat.le_trans hi (Nat.mul_le_mul_right _ hh))⟩

theorem Gap.subset (g : Gap P a b) (sub : ∀ n, Q n → P n) : Gap Q a b := by
  obtain ⟨N,f⟩ := g
  exact ⟨N,fun k hk m lo hi q => f k hk m lo hi (sub m q)⟩

theorem ND.subset (nd : ND P) (sub : ∀ n, Q n → P n) : ND Q := by
  intro a b ha hab
  obtain ⟨r,l,h,hl,lh,hh,g⟩ := nd a b ha hab
  exact ⟨r,l,h,hl,lh,hh,g.subset sub⟩

theorem Gap.shift (g : Gap P a b) (r : Nat) : Gap P (a*2^r) (b*2^r) := by
  obtain ⟨N,f⟩ := g
  refine ⟨N,?_⟩
  intro k hk m lo hi
  exact f (r+k) (by omega) m (by simpa only [Nat.pow_add,Nat.mul_assoc] using lo)
    (by simpa only [Nat.pow_add,Nat.mul_assoc] using hi)

private theorem Gap.join (f : Gap P a b) (g : Gap P l h) (overlap : l ≤ b) :
    Gap P a h := by
  obtain ⟨N,u⟩ := f
  obtain ⟨M,v⟩ := g
  refine ⟨N+M,?_⟩
  intro k hk m lo hi
  by_cases t : m ≤ b*2^k
  · exact u k (by omega) m lo t
  · have := Nat.mul_le_mul_right (2^k) overlap
    exact v k (by omega) m (by omega) hi

/-- The power bracketing a sufficiently large positive integer. -/
theorem bracket (ha : 0 < a) {N m : Nat} (hm : a*2^N ≤ m) :
    ∃ k, N ≤ k ∧ a*2^k ≤ m ∧ m < a*2^(k+1) := by
  have grow (k : Nat) : a*2^k < a*2^(k+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega)) ha
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction u with
  | zero => exact ⟨N,Nat.le_refl _,Nat.le_refl _,grow N⟩
  | succ u ih =>
    obtain ⟨k,hk,h₁,h₂⟩ := ih
    by_cases e : a*2^N+u+1 < a*2^(k+1)
    · exact ⟨k,hk,by omega,e⟩
    · have := grow (k+1)
      exact ⟨k+1,by omega,by omega,by omega⟩

private theorem Gap.tail (g : Gap P a b) (ha : 0 < a) (wide : 2*a ≤ b) :
    ∃ N, ∀ m, N ≤ m → ¬ P m := by
  obtain ⟨N,f⟩ := g
  refine ⟨a*2^N,?_⟩
  intro m hm
  obtain ⟨k,hk,lo,hi⟩ := bracket ha hm
  apply f k hk m lo
  have up := Nat.mul_le_mul_right (2^k) wide
  rw [Nat.pow_succ,show a*(2^k*2) = 2*a*2^k by ac_rfl] at hi
  omega

/-- The margins are measured in fixed coordinates before dyadic scaling. -/
def Transfer (P : Nat → Prop) :=
  ∀ a b : Nat, 0 < a → a+4 < b → Gap P a b → Gap P (3*a+3) (3*b-3)

private theorem iterated (f : Transfer P) (g : Gap P a b) (ha : 0 < a) (hab : a+4 < b)
    (n : Nat) : Gap P ((a+2)*3^n-2) ((b-2)*3^n+2) := by
  induction n with
  | zero => simpa [show b-2+2 = b by omega] using g
  | succ n ih =>
    have left := Nat.le_mul_of_pos_right (a+2) (show 0 < 3^n from Nat.pow_pos (by decide))
    have lt := Nat.mul_lt_mul_of_pos_right (show a+2 < b-2 by omega)
      (show 0 < 3^n from Nat.pow_pos (by decide))
    have h := f _ _ (by omega) (by omega) ih
    rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    exact h.inside (by omega) (by omega)

open Long.PhaseScale

private theorem chain {x y : Nat} (hx : Smooth x) (hy : Smooth y) (xy : x < y)
    (fits : a*y ≤ b*x) (g : ∀ c, Smooth c → Gap P (a*c) (b*c)) (n : Nat) :
    ∀ c, Smooth c → Gap P (a*c*x^n) (b*c*y^n) := by
  have mul {s t : Nat} (hs : Smooth s) (ht : Smooth t) : Smooth (s*t) := by
    obtain ⟨i,j,rfl⟩ := hs
    obtain ⟨k,l,rfl⟩ := ht
    exact ⟨i+k,j+l,by rw [Nat.pow_add,Nat.pow_add]; ac_rfl⟩
  induction n with
  | zero => simpa using g
  | succ n ih =>
    intro c hc
    have left := ih (c*x) (mul hc hx)
    have right := ih (c*y) (mul hc hy)
    have middle : a*(c*y)*x^n ≤ b*(c*x)*y^n := by
      calc
        _ = a*y*c*x^n := by ac_rfl
        _ ≤ b*x*c*y^n := Nat.mul_le_mul (Nat.mul_le_mul_right _ fits)
          (Nat.pow_le_pow_left (Nat.le_of_lt xy) _)
        _ = _ := by ac_rfl
    rw [Nat.pow_succ,Nat.pow_succ,show a*c*(x^n*x) = a*(c*x)*x^n by ac_rfl,
      show b*c*(y^n*y) = b*(c*y)*y^n by ac_rfl]
    exact left.join right middle

/-- One open gap and the local transfer suffice. Each dilation may
have a different threshold for the binary scale. -/
theorem finite_of_gap (f : Transfer P) (ha : 0 < a) (hab : a < b) (g : Gap P a b) :
    ∃ N, ∀ m, N ≤ m → ¬ P m := by
  let l := a*8+2
  let h := b*8-2
  have hl : 0 < l := by unfold l; omega
  have lh : l < h := by unfold l h; omega
  have smooth (c : Nat) (hc : Smooth c) : Gap P (l*c) (h*c) := by
    obtain ⟨i,j,rfl⟩ := hc
    have base : Gap P (a*8) (b*8) := g.shift 3
    have s := iterated f base (by omega) (by omega) j
    have t : Gap P (l*3^j) (h*3^j) := s.inside (by unfold l; omega) (by unfold h; omega)
    rw [Nat.mul_comm (4^i),← Nat.mul_assoc,← Nat.mul_assoc,
      show (4:Nat)^i = 2^(2*i) by rw [Nat.pow_mul]]
    exact t.shift (2*i)
  obtain ⟨x,y,hx,hy,xy,near,_⟩ := close l hl
  have pos : 0 < x := by
    obtain ⟨i,j,rfl⟩ := hx
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have fits := Nat.le_trans (Nat.le_of_lt near) (Nat.mul_le_mul_right x lh)
  obtain ⟨k,_,big,_⟩ := overtakes pos xy
  have gap := chain hx hy xy fits smooth (k+1) 1 ⟨0,0,rfl⟩
  rw [Nat.mul_one,Nat.mul_one] at gap
  apply gap.tail (Nat.mul_pos hl (Nat.pow_pos pos))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_of_lt lh) big

end IMark.Dyadic
