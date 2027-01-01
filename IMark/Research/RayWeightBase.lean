import IMark.Research.RayWeightQuadratic

/-!
# Removing factors of the base prime to six

If c divides b and is prime to six, the c-part of a distance between
aligned blocks cannot affect the two relevant prime-power parts. This
permits (bc)^(2k) tests in length O_b((b²c)^(2k)). The square exponent
here just makes the width and the room integral without square roots.
-/

namespace IMark.Long.OffsetGrid.WeightBase

open Rank GrowthWeight Complexity WeightPair

variable {u v b c A X Z t d i J k N a : Nat} {f F : Nat → Nat}

structure Admits (b c : Nat) : Prop where
  divides : c ∣ b
  two : Nat.Coprime 2 c
  three : Nat.Coprime 3 c

def tests (b c k : Nat) := (b*c)^(2*k)
def side (b c J k : Nat) := b^J*(b^2*c)^k

theorem tests_eq (b c k : Nat) : tests b c k = b^(2*k)*(c^k)^2 := by
  rw [tests,Nat.mul_pow,Nat.mul_comm 2 k,Nat.pow_mul c]

theorem side_eq (b c J k : Nat) : side b c J k = b^J*b^(2*k)*c^k := by
  rw [side,Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]

theorem Admits.pos (h : Admits b c) : 0 < c := by
  cases c with
  | zero => have d := h.two;contradiction
  | succ => omega

private theorem thin_mul (h : Admits b c) (e : Thin d t) (i : Nat) :
    Thin (d*c^i) t := by
  obtain ⟨p,j,z,prime,prod,unit,small⟩ := e
  have cop : Nat.Coprime p c := by rcases prime with rfl|rfl;exact h.two;exact h.three
  refine ⟨p,j,z*c^i,prime,by rw [prod,Nat.mul_assoc],?_,small⟩
  exact fun dv => unit ((cop.pow_right i).dvd_of_dvd_mul_right dv)

private theorem thin_spacing (h : Admits b c) (hb : 1 < b)
    (big : 30*A < t^2) (pa : 0 < A) (pd : 0 < d)
    (le : d ≤ tests b c k) : Thin (30*(A*b^(2*k))*d) (t*b^(2*k)) := by
  obtain ⟨m,e⟩ := h.divides
  let x := b^(2*k)
  let y := m^(2*k)
  have px : 0 < x := Nat.pow_pos (by omega)
  have py : 0 < y := Nat.pow_pos (by
    by_cases z : m=0
    · rw [z,Nat.mul_zero] at e;omega
    omega)
  have eq : x=c^(2*k)*y := by unfold x y;rw [e,Nat.mul_pow]
  rw [tests,Nat.mul_pow] at le
  have l := Nat.mul_le_mul_left y le
  have e' : y*(b^(2*k)*c^(2*k))=x^2 := by
    change y*(x*c^(2*k))=x^2
    rw [Nat.pow_two]
    calc
      _ = x*(c^(2*k)*y) := by ac_rfl
      _ = x*x := by rw [← eq]
  rw [e'] at l
  have upper := Nat.mul_le_mul_left (30*A) l
  have lt := Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (n := 2) px)
  have bound : 30*A*(y*d) < (t*x)^2 := by rw [Nat.mul_pow];exact Nat.lt_of_le_of_lt upper lt
  have ok := short_factor (Nat.mul_pos (Nat.mul_pos (by decide) pa) (Nat.mul_pos py pd)) bound
  have res := thin_mul h ok (2*k)
  have fact : 30*A*(y*d)*c^(2*k)=30*(A*x)*d := by rw [eq];ac_rfl
  rw [fact] at res
  exact res

private theorem square_room (big : 10000000 < A) (px : 0 < X) (pz : 0 < Z) :
    30*(A*X)*(X*Z^2)+2*(A*X) < (A*X*Z)^2 := by
  have deflate : 0 < X*Z^2 := Nat.mul_pos px (Nat.pow_pos pz)
  have le := Nat.le_mul_of_pos_right (A*X) deflate
  have grow := Nat.mul_lt_mul_of_pos_right (show 32 < A by omega)
    (Nat.mul_pos (Nat.mul_pos (show 0 < A by omega) px) deflate)
  have e : A*(A*X*(X*Z^2))=(A*X*Z)^2 := by rw [Nat.pow_two,Nat.pow_two];ac_rfl
  rw [e] at grow
  rw [Nat.mul_assoc 30]
  omega

private theorem scale_ok (big : 10000000 < A) : 30*A < (A/500)^2 := by
  have grow := Nat.mul_le_mul_right (A/500) (show 16000 ≤ A/500 by omega)
  rw [Nat.pow_two]
  omega

theorem count (g : Star u v) (hb : 1 < b) (h : Admits b c)
    (M : DigitMachine b N F) (sep : f 1 ≠ f 2) (big : 10000000 < b^J)
    (room : Large u v a (side b c J k)) :
    ∃ errors : List Nat, errors.Nodup ∧ tests b c k+1 ≤ errors.length+N ∧
      ∀ m ∈ errors, a < m ∧ m < a+(side b c J k)^2 ∧ Error u v a f F m := by
  let n := b^J/500*b^(2*k)
  have px : 0 < b^(2*k) := Nat.pow_pos (by omega)
  have pz : 0 < c^k := Nat.pow_pos h.pos
  have positive : 0 < side b c J k := by
    rw [side_eq]
    exact Nat.mul_pos (Nat.mul_pos (by omega) px) pz
  have wide : 455*n < b^(J+2*k) := by
    rw [Nat.pow_add]
    unfold n
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) px
  have fit : n ≤ side b c J k := by
    rw [side_eq]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : b^J/500 ≤ b^J))
      (Nat.le_mul_of_pos_right _ pz)
  apply count_on g hb M sep room positive wide fit
  · rw [Nat.pow_add,side_eq,tests_eq]
    exact square_room big px pz
  intro d pos cap
  rw [Nat.pow_add]
  exact thin_spacing h hb (scale_ok big) (by omega) pos cap

end IMark.Long.OffsetGrid.WeightBase
