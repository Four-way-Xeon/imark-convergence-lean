import IMark.Research.GrowthComplexity

/-!
# Long valuation blocks from unbounded projection weights

The heavy residue class need not be zero modulo five. Start at
DB, in that same residue class, and look at DB + 5t. Here D
is the product of powers of 2 and 3 just above L.
At every division descendant A B + 5s the coefficient A is
divisible by 6 and at most D. By arranging B modulo a much
larger power of three, both subtraction options are losing at
all these descendants simultaneously. The two-prime word is
therefore visible in the full values on this progression.
-/

namespace IMark.Long.GrowthWeight

open OffsetGrid GrowthBits
open Rank (Star)
open IMark.Pair (bit double triple)

variable {u v k L A B D m x y r s t p q : Nat}

/-- High weights on a two-sided interval in one residue class. -/
structure Zone (u v x r : Nat) : Prop where
  left : 5*r < x
  high : ∀ y, x ≤ y + 5*r → y ≤ x + 5*r → y%5 = x%5 → r ≤ weight u v y

theorem zone_of_weight (g : Star u v) (h : 3*r+13 ≤ weight u v x) :
    Zone u v (x-5*r) r := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have z := Waves14.zone_of_weight h
    exact ⟨z.left,z.high⟩
  · have z := Waves23.zone_of_weight h
    exact ⟨z.left,z.high⟩

theorem Zone.sub (h : Zone u v x r) (hl : x+5*s ≤ y+5*r)
    (hr : y+5*s ≤ x+5*r) (hm : y%5 = x%5) : Zone u v y s := by
  have := h.left
  refine ⟨by omega,?_⟩
  intro z h₁ h₂ h₃
  exact Nat.le_trans (by omega) (h.high z (by omega) (by omega) (h₃.trans hm))

theorem Zone.half (h : Zone u v x r) (he : 2*y = x) (hs : 2*s ≤ r) :
    Zone u v y s := by
  have := h.left
  refine ⟨by omega,?_⟩
  intro z hl hr hm
  by_cases ht : s = 0
  · omega
  have hw := h.high (2*z) (by omega) (by omega) (by omega)
  have hz := weight_pos.mp (show 0 < weight u v (2*z) by omega)
  rw [weight_eq hz,half_exact (Nat.dvd_mul_right 2 z),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hw
  omega

theorem Zone.third (h : Zone u v x r) (he : 3*y = x) (hs : 3*s ≤ r) :
    Zone u v y s := by
  have := h.left
  refine ⟨by omega,?_⟩
  intro z hl hr hm
  by_cases ht : s = 0
  · omega
  have hw := h.high (3*z) (by omega) (by omega) (by omega)
  have hz := weight_pos.mp (show 0 < weight u v (3*z) by omega)
  rw [weight_eq hz,third_exact (Nat.dvd_mul_right 3 z),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hw
  omega

theorem local_rule (g : Star u v) (hm : v ≤ m)
    (left : value u v (m-v) = 0) (right : value u v (m-u) = 0) :
    Rule (value u v) symbol m := by
  intro b core half third
  rw [real_follows g.pos.1 g.pos.2 0 _ (by omega),left,right]
  have pos : 0 < m := Nat.lt_of_lt_of_le (Nat.lt_trans g.pos.1 g.pos.2) hm
  by_cases h₂ : 2 ∣ m
  · by_cases h₃ : 3 ∣ m
    · simp [divValues,divisions,pos,h₂,h₃,half h₂,third h₃]
      cases b <;> decide
    · simp [divValues,divisions,pos,h₂,h₃,half h₂]
      cases b <;> decide
  · by_cases h₃ : 3 ∣ m
    · simp [divValues,divisions,pos,h₂,h₃,third h₃]
      cases b <;> decide
    · simp [divValues,divisions,pos,h₂,h₃,core h₂ h₃]
      decide

/-- In an ordinary part of a heavy interval, the current position
need not be a multiple of five. -/
theorem Zone.flanks (h : Zone u v x r) (g : Star u v) (wide : 13000*3^k+L+2 ≤ r)
    (ht : 0 < t) (hl : t ≤ L) (q : Nat) (lo : 3^k*q+100 ≤ x+5*t)
    (hi : 2*(x+5*t)+30 < 2*(3^k*q)+3^k) :
    value u v (x+5*t-v) = 0 ∧ value u v (x+5*t-u) = 0 := by
  have hx := h.left
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have z : Waves14.Zone x r := ⟨h.left,h.high⟩
    have top : Waves14.Zone (x+5*t) (76*3^k) := z.sub (by omega) (by omega) (by omega)
    have prev : Waves14.Zone (x+5*t-5) (76*3^k) := z.sub (by omega) (by omega) (by omega)
    have eq : 3^k*(2*q) = 2*(3^k*q) := by ac_rfl
    have a := Waves14.regular (t := 2*q) top (by omega) (by omega)
    have b := Waves14.regular (t := 2*q) prev (by omega) (by omega)
    refine ⟨?_,a.1⟩
    rw [show x+5*t-4 = x+5*t-5+1 by omega]
    exact b.2
  · have z : Waves23.Zone x r := ⟨h.left,h.high⟩
    have prev : Waves23.Zone (x+5*t-5) (13000*3^k) := z.sub (by omega) (by omega) (by omega)
    have away : ¬ Waves23.Near (x+5*t-5) k := by
      rintro ⟨_,⟨a,rfl⟩,l,h'⟩
      by_cases ha : a ≤ q
      · have := Nat.mul_le_mul_left (3^k) ha
        omega
      have h' := Nat.mul_le_mul_left (3^k) (show q+1 ≤ a by omega)
      rw [Nat.mul_succ] at h'
      omega
    have a := Waves23.regular prev away
    constructor
    · rw [show x+5*t-3 = x+5*t-5+2 by omega]
      exact a.1
    · rw [show x+5*t-2 = x+5*t-5+3 by omega]
      exact a.2

/-- The residue of B is positive and small relative to the modulus,
even after multiplication by the largest coefficient D. -/
structure Frame (B L k D : Nat) : Prop where
  size : 2*(D*104+5*L)+30 < 3^k
  shift : ∃ q s, 100 ≤ s ∧ s ≤ 104 ∧ B = 3^k*q+s

def radius (L k : Nat) := 13000*3^k+L+2

theorem Frame.flanks (h : Frame B L k D) (g : Star u v)
    (zone : Zone u v (A*B) (A*radius L k))
    (ha : 0 < A) (ha' : A ≤ D) (ht : 0 < t) (hl : t ≤ L) :
    value u v (A*B+5*t-v) = 0 ∧ value u v (A*B+5*t-u) = 0 := by
  obtain ⟨q,s,lo,hi,eq⟩ := h.shift
  have left := Nat.le_mul_of_pos_left s ha
  have right := Nat.mul_le_mul ha' hi
  have size := h.size
  have start : A*B = 3^k*(A*q)+A*s := by rw [eq,Nat.mul_add,Nat.mul_left_comm A]
  exact zone.flanks g (Nat.le_mul_of_pos_left (radius L k) ha) ht hl (A*q)
    (by omega) (by omega)

theorem Frame.rule (h : Frame B L k D) (g : Star u v)
    (zone : Zone u v (A*B) (A*radius L k))
    (ha : 0 < A) (ha' : A ≤ D) (ht : 0 < t) (hl : t ≤ L) :
    Rule (value u v) symbol (A*B+5*t) := by
  obtain ⟨left,right⟩ := h.flanks g zone ha ha' ht hl
  exact local_rule g (by unfold Star at g; omega) left right

/-- The comparison word is read at A B + t. Multiplying just the
offset by five leaves all relevant exact divisions unchanged. -/
theorem evaluate {R : Nat} (hB : 12 ≤ B)
    (rule : ∀ a i j s, Zone u v (a*B) (a*R) → 0 < a → a ≤ D → 0 < s → s ≤ L →
      a = 2^i*3^j → s < 2^i → s < 3^j → Rule (value u v) symbol (a*B+5*s))
    (zone : Zone u v (A*B) (A*R))
    (ha : 0 < A) (ha' : A ≤ D) (ht : 0 < t) (hl : t ≤ L)
    (power : A = 2^p*3^q) (small₂ : t < 2^p) (small₃ : t < 3^q) :
    value u v (A*B+5*t) = symbol (bit (A*B+t)) := by
  induction t using Nat.strongRecOn generalizing A p q with
  | ind t ih =>
    cases p with
    | zero => rw [Nat.pow_zero] at small₂; omega
    | succ p =>
    cases q with
    | zero => rw [Nat.pow_zero] at small₃; omega
    | succ q =>
    have a₂ : A = 2*(2^p*3^(q+1)) := by rw [power,Nat.pow_succ]; ac_rfl
    have a₃ : A = 3*(2^(p+1)*3^q) := by rw [power,Nat.pow_succ 3]; ac_rfl
    have d₂ : 2 ∣ A := ⟨_,a₂⟩
    have d₃ : 3 ∣ A := ⟨_,a₃⟩
    have e₂ : 2*(A/2*B) = A*B := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' d₂]
    have e₃ : 3*(A/3*B) = A*B := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' d₃]
    apply rule A (p+1) (q+1) t zone ha ha' ht hl power small₂ small₃
    · intro h₂ h₃
      have lower := Nat.le_mul_of_pos_left B ha
      rw [bit]
      simp [show ¬ 2 ∣ A*B+t by omega,show ¬ 3 ∣ A*B+t by omega,
        show A*B+t ≠ 5 by omega,show A*B+t ≠ 11 by omega]
    · intro div
      have sub : Zone u v (A/2*B) (A/2*R) := zone.half e₂
        (by rw [← Nat.mul_assoc,Nat.mul_div_cancel' d₂]; exact Nat.le_refl _)
      have e := ih (t/2) (by omega) sub (by omega) (by omega) (by omega) (by omega)
        (show A/2 = 2^p*3^(q+1) by omega) (by rw [Nat.pow_succ] at small₂; omega) (by omega)
      have flip := double (t := A/2*B+t/2) (by omega)
      rw [show 2*(A/2*B+t/2) = A*B+t by omega] at flip
      rw [show (A*B+5*t)/2 = A/2*B+5*(t/2) by omega,flip,Bool.not_not]
      exact e
    · intro div
      have sub : Zone u v (A/3*B) (A/3*R) := zone.third e₃
        (by rw [← Nat.mul_assoc,Nat.mul_div_cancel' d₃]; exact Nat.le_refl _)
      have e := ih (t/3) (by omega) sub (by omega) (by omega) (by omega) (by omega)
        (show A/3 = 2^(p+1)*3^q by omega) (by omega) (by rw [Nat.pow_succ] at small₃; omega)
      have flip := triple (t := A/3*B+t/3) (by omega)
      rw [show 3*(A/3*B+t/3) = A*B+t by omega] at flip
      rw [show (A*B+5*t)/3 = A/3*B+5*(t/3) by omega,flip,Bool.not_not]
      exact e

theorem Frame.exact (h : Frame B L k D) (g : Star u v)
    (zone : Zone u v (A*B) (A*radius L k))
    (ha : 0 < A) (ha' : A ≤ D) (ht : 0 < t) (hl : t ≤ L)
    (power : A = 2^p*3^q) (small₂ : t < 2^p) (small₃ : t < 3^q) :
    value u v (A*B+5*t) = symbol (bit (A*B+t)) :=
  evaluate (by obtain ⟨_,_,_,_,_⟩ := h.shift; omega)
    (fun _ _ _ _ z e l p s _ _ _ => h.rule g z e l p s)
    zone ha ha' ht hl power small₂ small₃

theorem next_power {d N : Nat} (hd : 1 < d) (hn : 0 < N) :
    ∃ k, N < d^k ∧ d^k ≤ d*N := by
  suffices s : ∀ j, N < d^j → ∃ k, N < d^k ∧ d^k ≤ d*N from s N (Nat.lt_pow_self hd)
  intro j
  induction j with
  | zero => intro h; rw [Nat.pow_zero] at h; omega
  | succ j ih =>
    intro h
    by_cases earlier : N < d^j
    · exact ih earlier
    refine ⟨j+1,h,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)

theorem align (x : Nat) (hd : ¬ 5 ∣ D) :
    ∃ s, 100 ≤ s ∧ s ≤ 104 ∧ (D*s)%5 = x%5 := by
  rcases (show D%5 = 1 ∨ D%5 = 2 ∨ D%5 = 3 ∨ D%5 = 4 by omega) with e|e|e|e
  · exact ⟨100+x%5,by omega,by omega,by rw [Nat.mul_mod,e]; omega⟩
  · exact ⟨100+(3*x)%5,by omega,by omega,by rw [Nat.mul_mod,e]; omega⟩
  · exact ⟨100+(2*x)%5,by omega,by omega,by rw [Nat.mul_mod,e]; omega⟩
  · exact ⟨100+(4*x)%5,by omega,by omega,by rw [Nat.mul_mod,e]; omega⟩

theorem choose_base (x : Nat) (hd : ¬ 5 ∣ D) (pos : 0 < D)
    (size : 2*(D*104+5*L)+30 < 3^k) :
    ∃ B, Frame B L k D ∧ x < D*B ∧ D*B ≤ x + D*(5*3^k+104) ∧ (D*B)%5 = x%5 := by
  obtain ⟨s,lo,hi,eq⟩ := align x hd
  let M := D*(5*3^k)
  have pm : 0 < M := Nat.mul_pos pos (by omega)
  let q := x/M+1
  have between : x < M*q ∧ M*q ≤ x+M := by
    have := Nat.div_add_mod x M
    have := Nat.mod_lt x pm
    unfold q
    rw [Nat.mul_succ]
    omega
  let B := 5*3^k*q+s
  have start : D*B = M*q+D*s := by unfold B M; rw [Nat.mul_add,← Nat.mul_assoc]
  have large := Nat.mul_le_mul_left D hi
  refine ⟨B,⟨size,5*q,s,lo,hi,by unfold B; rw [Nat.mul_comm 5, Nat.mul_assoc]⟩,
    by omega,?_,?_⟩
  · rw [Nat.mul_add D (5*3^k)]
    change D*B ≤ x+(M+D*104)
    omega
  · have h₅ : 5 ∣ M*q := Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) D) q
    rw [start,Nat.add_mod,Nat.mod_eq_zero_of_dvd h₅,Nat.zero_add,Nat.mod_mod,eq]

/-! ## A quadratic threshold

Choose B = 27(3b+1). If A = 2^p 3^q then both AB and 2AB
have exactly q+3 factors of three. At each stage use modulus
3^(q+4). The distance to the closest multiple is 27·3^q,
more than enough for the offsets t < 3^q still being read.
The radius needed at coefficient A is only a constant times A. -/

variable {b : Nat}

/-- Both AB and 2AB are separated from the exceptional classes.
Changing p by one gives the second assertion from the first. -/
private theorem gap (p q b : Nat) :
    ∃ i, 3^(q+4)*i+27*3^q ≤ 2^p*3^q*(27*(3*b+1)) ∧
      2^p*3^q*(27*(3*b+1)) + 27*3^q ≤ 3^(q+4)*(i+1) := by
  let c := 2^p*(3*b+1)
  have odd : ¬ 3 ∣ c := by
    intro e
    have := ((by decide : Nat.Coprime 3 2).pow_right p).dvd_of_dvd_mul_left e
    omega
  have lo := Nat.mul_le_mul_left (27*3^q) (show 3*(c/3)+1 ≤ c by omega)
  have hi := Nat.mul_le_mul_left (27*3^q) (show c ≤ 3*(c/3)+2 by omega)
  rw [Nat.mul_add (27*3^q) (3*(c/3)),← Nat.mul_assoc (27*3^q) 3 (c/3)] at lo hi
  have eq : 2^p*3^q*(27*(3*b+1)) = 27*3^q*c := by unfold c; ac_rfl
  have m : 3^(q+4) = 27*3^q*3 := by
    rw [Nat.pow_add,show 3^4 = 27*3 by decide]
    ac_rfl
  refine ⟨c/3,?_⟩
  rw [Nat.mul_succ (3^(q+4)) (c/3),m,eq]
  constructor <;> omega

private theorem sampled_rule (g : Star u v) (eq : B = 27*(3*b+1))
    (z : Zone u v (A*B) (A*1060000)) (he : A = 2^p*3^q)
    (ht : 0 < t) (small : t < 3^q) :
    Rule (value u v) symbol (A*B+5*t) := by
  have hx := z.left
  have lo : 3^q ≤ A := by rw [he]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have pow : 3^(q+4) = 3^q*81 := Nat.pow_add 3 q 4
  have qq : 3 ≤ 3^q := by
    have e : 1 ≤ q := by cases q <;> simp_all
    exact Nat.pow_le_pow_right (by decide : 0 < 3) e
  have h₀ := g
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨i,left,right⟩ := gap (p+1) q b
    have base : 2^(p+1)*3^q*(27*(3*b+1)) = 2*(A*B) := by
      rw [he,eq,Nat.pow_succ]; ac_rfl
    rw [base] at left right
    rw [Nat.mul_succ] at right
    have zone : Waves14.Zone (A*B) (A*1060000) := ⟨z.left,z.high⟩
    have top : Waves14.Zone (A*B+5*t) (76*3^(q+4)) := zone.sub (by omega) (by omega) (by omega)
    have prev : Waves14.Zone (A*B+5*t-5) (76*3^(q+4)) :=
      zone.sub (by omega) (by omega) (by omega)
    have first := Waves14.regular (t := i) top (by omega) (by omega)
    have next := Waves14.regular (t := i) prev (by omega) (by omega)
    apply local_rule h₀ (by omega) _ first.1
    rw [show A*B+5*t-4 = A*B+5*t-5+1 by omega]
    exact next.2
  · obtain ⟨i,left,right⟩ := gap p q b
    rw [← he,← eq] at left right
    rw [Nat.mul_succ] at right
    have zone : Waves23.Zone (A*B) (A*1060000) := ⟨z.left,z.high⟩
    have prev : Waves23.Zone (A*B+5*t-5) (13000*3^(q+4)) :=
      zone.sub (by omega) (by omega) (by omega)
    have away : ¬ Waves23.Near (A*B+5*t-5) (q+4) := by
      rintro ⟨_,⟨j,rfl⟩,hj,hj'⟩
      by_cases a : j ≤ i
      · have := Nat.mul_le_mul_left (3^(q+4)) a; omega
      have b := Nat.mul_le_mul_left (3^(q+4)) (show i+1 ≤ j by omega)
      rw [Nat.mul_succ] at b
      omega
    have e := Waves23.regular prev away
    apply local_rule h₀ (by omega)
    · rw [show A*B+5*t-3 = A*B+5*t-5+2 by omega]
      exact e.1
    · rw [show A*B+5*t-2 = A*B+5*t-5+3 by omega]
      exact e.2

private theorem choose (x : Nat) (hd : ¬ 5 ∣ D) (pos : 0 < D) :
    ∃ b B, B = 27*(3*b+1) ∧ x < D*B ∧ D*B ≤ x + D*756 ∧ (D*B)%5 = x%5 := by
  obtain ⟨s,_,_,eq⟩ := align x hd
  let M := D*405
  have pm : 0 < M := by unfold M; omega
  let q := x/M+1
  have between : x < M*q ∧ M*q ≤ x+M := by
    have := Nat.div_add_mod x M
    have := Nat.mod_lt x pm
    unfold q
    rw [Nat.mul_succ]
    omega
  let r := (s+3)%5
  let b := 5*q+r
  let B := 27*(3*b+1)
  have start : D*B = M*q+D*(27*(3*r+1)) := by
    rw [show B = 405*q+27*(3*r+1) by unfold B b; omega,Nat.mul_add D,← Nat.mul_assoc]
  have upper := Nat.mul_le_mul_left D (show 27*(3*r+1) ≤ 351 by unfold r; omega)
  have residue : B%5 = s%5 := by unfold B b r; omega
  refine ⟨b,B,rfl,by omega,?_,?_⟩
  · unfold M at *
    omega
  · rw [Nat.mul_mod,residue,← Nat.mul_mod]
    exact eq

/-- An exact sample of length L from one weight of order L².
Each sample point lies strictly to the left of x. -/
theorem word_of_weight (g : Star u v) (hL : 0 < L)
    (high : 20000000*L^2 ≤ weight u v x) :
    ∃ a, 5*L < a ∧ a+5*L < x ∧ a%5 = x%5 ∧
      ∀ t, 0 < t → t ≤ L → value u v (a+5*t) = symbol (bit (a+t)) := by
  obtain ⟨p,hp,up⟩ := next_power (by decide : 1 < 2) hL
  obtain ⟨q,hq,uq⟩ := next_power (by decide : 1 < 3) hL
  let D := 2^p*3^q
  have pd : 0 < D := Nat.mul_pos (by omega) (by omega)
  have size : L < D := Nat.lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ (by omega))
  have lim : D ≤ 6*L^2 := by
    apply Nat.le_trans (Nat.mul_le_mul up uq)
    rw [Nat.pow_two,show 6 = 2*3 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have cop : Nat.Coprime 5 D := ((by decide : Nat.Coprime 5 2).pow_right p).mul_right
    ((by decide : Nat.Coprime 5 3).pow_right q)
  have good : ¬ 5 ∣ D := fun hd => by have := cop.eq_one_of_dvd hd; omega
  let r := D*1060756
  have ll : 0 < L^2 := Nat.pow_pos hL
  have z := zone_of_weight (r := r) g (x := x) (by unfold r; omega)
  have left := z.left
  obtain ⟨b,B,eq,lo,hi,residue⟩ := choose (x-5*r) good pd
  have sub : Zone u v (D*B) (D*1060000) := z.sub
    (by unfold r at *; omega) (by unfold r at *; omega) residue
  refine ⟨D*B,?_,?_,?_,?_⟩
  · unfold r at *; omega
  · unfold r at *; omega
  · omega
  intro t ht hl
  exact evaluate (by omega) (fun _ _ _ _ z _ _ st _ e _ s => sampled_rule g eq z e st s)
    sub pd (Nat.le_refl D) ht hl rfl (by omega) (by omega)

open Complexity

variable {n W : Nat}

/-- All n² witnessing starts can be taken in a single progression
strictly to the left of the high-weight position. -/
theorem distinct_of_weight (g : Star u v) (hn : 0 < n)
    (high : 20000000*(n^2+54*n)^2 ≤ weight u v x) (hw : 270*n ≤ W) :
    ∃ a, a+5*(n^2+54*n) < x ∧ a%5 = x%5 ∧
      ∀ i j, i < j → j < n^2 →
        blockId u v W (a+5*(i+1)) ≠ blockId u v W (a+5*(j+1)) := by
  obtain ⟨a,ha,far,eq,word⟩ := word_of_weight g (by omega) high
  refine ⟨a,far,eq,?_⟩
  intro i j lt hj e
  have same : PairExample.Same (a+(i+1)) (a+(j+1)) (54*n) := by
    intro r hr
    have he := blockId_eq_iff.mp e (5*r) (by omega)
    rw [show a+5*(i+1)+5*r = a+5*(i+1+r) by omega,
      show a+5*(j+1)+5*r = a+5*(j+1+r) by omega,
      word _ (by omega) (by omega),word (j+1+r) (by omega) (by omega)] at he
    rw [Nat.add_assoc, Nat.add_assoc a (j+1)]
    exact symbol_inj he
  have := same.separation hn (by omega) (by omega)
  omega

theorem many_of_weight (g : Star u v)
    (high : 20000000*(n^2+54*n)^2 ≤ weight u v x) (hw : 270*n ≤ W) :
    n^2 ≤ factorCount u v W := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨a,_,_,different⟩ := distinct_of_weight g (by omega) high hw
  let key (i : Nat) := blockId u v W (a+5*(i+1))
  have nd : ((List.range (n^2)).map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map,List.getElem_range]
    simp only [List.length_map,List.length_range] at hi hj
    exact different i j hij hj
  have hs : (List.range (n^2)).map key ⊆ dictionary u v W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact mem_dictionary.mpr ⟨a+5*(i+1),rfl⟩
  simpa [factorCount] using nd.length_le_of_subset hs

/-- A convenient form for comparing with linear complexity at
a single length. -/
theorem at_length (g : Star u v)
    (high : 20000000*((W/270)^2+54*(W/270))^2 ≤ weight u v x) :
    W^2 ≤ 540^2 * factorCount u v W := by
  by_cases large : 270 ≤ W
  · have hz : W ≤ 540*(W/270) := by omega
    have hsq := Nat.pow_le_pow_left hz 2
    rw [Nat.mul_pow] at hsq
    exact Nat.le_trans hsq (Nat.mul_le_mul_left _ (many_of_weight g high (by omega)))
  · have h₁ : 1 ≤ factorCount u v W := by
      have hmem : blockId u v W 0 ∈ dictionary u v W := mem_dictionary.mpr ⟨0,rfl⟩
      exact List.length_pos_of_mem hmem
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega : W ≤ 540) 2)
      (Nat.le_mul_of_pos_right _ h₁)

/-- Unbounded weights in any residue classes force a quadratic
lower bound for the full word. -/
theorem quadratic (g : Star u v) (h : Unbounded u v) (W : Nat) :
    W^2 ≤ 540^2 * factorCount u v W := by
  obtain ⟨_,high⟩ := h (20000000*((W/270)^2+54*(W/270))^2)
  exact at_length g (Nat.le_of_lt high)

/-- The bound from a hypothetical automaton is explicit and
polynomial in the base and number of states. -/
def limit (b N : Nat) :=
  let n := b*(540^2*2*(N*N)+1)/270
  20000000*(n^2+54*n)^2

theorem weight_lt_of_machine {N : Nat} (g : Star u v) (hb : 1 < b)
    (M : DigitMachine b N (value u v)) (x : Nat) : weight u v x < limit b N := by
  apply Classical.byContradiction
  intro fail
  let K := 540^2*2*(N*N)+1
  obtain ⟨k,large,small⟩ := next_power hb (show 0 < K by unfold K; omega)
  have le : b^k/270 ≤ b*K/270 := Nat.div_le_div_right small
  have high : 20000000*((b^k/270)^2+54*(b^k/270))^2 ≤ weight u v x := by
    apply Nat.le_trans _ (Nat.le_of_not_gt fail)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add
      (Nat.pow_le_pow_left le _) (Nat.mul_le_mul_left _ le)) _)
  have e := Nat.le_trans (at_length g high) (Nat.mul_le_mul_left _ (M.count hb k))
  have eq : 540^2*(2*b^k*(N*N)) = 540^2*2*(N*N)*b^k := by ac_rfl
  rw [Nat.pow_two,eq] at e
  have small' := Nat.le_of_mul_le_mul_right e (Nat.pow_pos (by omega : 0 < b))
  unfold K at large
  omega

theorem not_automatic (g : Star u v) (h : Unbounded u v) (hb : 1 < b) :
    ¬ Automatic b (value u v) := by
  rintro ⟨N,⟨M⟩⟩
  obtain ⟨x,high⟩ := h (limit b N)
  exact Nat.lt_asymm high (weight_lt_of_machine g hb M x)

/-- This particular obstruction to uniform convergence always
comes with the stronger complexity obstruction to automaticity. -/
theorem unbounded_consequences (g : Star u v) (h : Unbounded u v) :
    (¬ ∃ c, PaperBound u v c) ∧ (∀ W, W^2 ≤ 540^2 * factorCount u v W) ∧
      ∀ b, 1 < b → ¬ Automatic b (value u v) :=
  ⟨OffsetGrid.no_bound g.pos.1 g.pos.2 (by unfold Star at g; omega) h,quadratic g h,
    fun _ => not_automatic g h⟩

end IMark.Long.GrowthWeight
