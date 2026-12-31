import IMark.Research.Grid

/-!
# One-sided neighbours on exact quotient triangles in the (2,3) game

A triangle tests just one neighbour of each quotient. For either side,
three spare levels suppress both subtraction options at the centre.
The centre is then a zero exactly when both its parents are nonzero.
Three applications of this rule give equality on the diagonal. Along
either axis the distance from a hit to the next hit is two or three.
-/

namespace IMark.Long.Neighbours23

open Tracks

abbrev Z (x : Nat) := value 2 3 x = 0

/-- The Boolean parameter selects the right neighbour when true. -/
def Side (right : Bool) (x : Nat) : Prop :=
  if right then Z (x+1) else Z (x-1)

/-- All divisions are exact, including on the last tested layer. -/
structure Patch (right : Bool) (x k : Nat) : Prop where
  pos : 0 < x
  dvd : 6^k ∣ x
  hit : ∀ i j, i+j ≤ k → Side right (x/2^i/3^j)

def Deep (right : Bool) : Prop := ∀ k, ∃ x, Patch right x k

variable {r : Bool} {x k m : Nat}

theorem Patch.top (h : Patch r x k) : Side r x := by
  simpa using h.hit 0 0 (by omega)

theorem Patch.trim (h : Patch r x k) (hm : m ≤ k) : Patch r x m :=
  ⟨h.pos,Nat.dvd_trans (Nat.pow_dvd_pow 6 hm) h.dvd,
    fun i j e => h.hit i j (by omega)⟩

theorem Patch.aligned (h : Patch r x (k+1)) : 6 ∣ x ∧ 6 ≤ x := by
  have hd := (Grid.divisibility h.dvd).1
  exact ⟨hd,Nat.le_of_dvd h.pos hd⟩

theorem Patch.half (h : Patch r x (k+1)) : Patch r (x/2) k := by
  have := h.aligned
  refine ⟨by omega,(Grid.divisibility h.dvd).2.1,?_⟩
  intro i j ij
  simpa only [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (2^i) 2,
    Nat.mul_assoc] using h.hit (i+1) j (by omega)

theorem Patch.third (h : Patch r x (k+1)) : Patch r (x/3) k := by
  have := h.aligned
  refine ⟨by omega,(Grid.divisibility h.dvd).2.2,?_⟩
  intro i j ij
  simpa only [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 3 (2^i),
    Nat.mul_comm (3^j) 3,Nat.mul_assoc] using h.hit i (j+1) (by omega)

theorem Patch.sixth (h : Patch r x (k+2)) : Patch r (x/6) k := by
  rw [show x/6 = x/2/3 by omega]
  exact h.half.third

theorem Patch.right (h : Patch true x k) : Z (x+1) := h.top

theorem Patch.left (h : Patch false x k) : Z (x-1) := h.top

/-- A right hit rules out the two preceding positions by subtraction. -/
theorem Patch.absent (h : Patch true x (k+1)) : ¬ Z (x-1) ∧ ¬ Z (x-2) := by
  have := h.aligned
  constructor
  · rw [show x-1 = x+1-2 by omega]
    exact sub_u_ne (by decide) (by omega) h.right
  · rw [show x-2 = x+1-3 by omega]
    exact sub_v_ne (by decide) (by omega) h.right

/-- If the fourth position on the left were absent, the third would
have to be present. This would leave the second without a blocker. -/
theorem Patch.four (h : Patch true x (k+2)) : Z (x-4) := by
  have := h.aligned
  obtain ⟨one,two⟩ := h.absent
  by_cases h₄ : Z (x-4)
  · exact h₄
  have h₃ : Z (x-3) := by
    by_cases h₃ : Z (x-3)
    · exact h₃
    have := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) one
      (by rwa [show x-1-3 = x-4 by omega]) (by rwa [show x-1-2 = x-3 by omega]))
    omega
  have h₅ : ¬ Z (x-5) := by
    rw [show x-5 = x-3-2 by omega]
    exact sub_u_ne (by decide) (by omega) h₃
  have g := gate_of_ne (by decide) (by decide) (by omega) two
    (by rwa [show x-2-3 = x-5 by omega]) (by rwa [show x-2-2 = x-4 by omega])
  rcases gate_cases g with ⟨_,z⟩|⟨_,_⟩
  · apply False.elim
    apply h.half.absent.1
    rwa [show x/2-1 = (x-2)/2 by omega]
  · omega

/-- Three spare levels also settle the fifth position on the left. -/
theorem Patch.five (h : Patch true x (k+3)) : Z (x-5) := by
  have := h.aligned
  have := h.half.aligned
  apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ x-5)).mpr
  refine ⟨?_,?_,fun g => by have := gate_dvd g; omega⟩
  · rw [show x-5-3 = 2*(x/2-4) by omega]
    exact fun z => quotient_ne (.inl rfl) (by omega) z h.half.four
  · rw [show x-5-2 = x-4-3 by omega]
    exact sub_v_ne (by decide) (by omega) h.four

theorem Patch.blocked (h : Patch r x (k+3)) : ¬ Z (x-3) ∧ ¬ Z (x-2) := by
  have := h.aligned
  cases r
  · constructor
    · rw [show x-3 = 3*(x/3-1) by omega]
      exact fun z => quotient_ne (.inr rfl) (by omega) z h.third.left
    · rw [show x-2 = 2*(x/2-1) by omega]
      exact fun z => quotient_ne (.inl rfl) (by omega) z h.half.left
  · refine ⟨?_,h.absent.2⟩
    rw [show x-3 = x-5+2 by omega]
    exact add_u_ne (by decide) h.five

/-- Only the two parents decide the centre, on either side. -/
theorem Patch.nor (h : Patch r x (k+3)) : Z x ↔ ¬ Z (x/2) ∧ ¬ Z (x/3) := by
  have := h.aligned
  constructor
  · intro hz
    exact ⟨quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2) = x by omega]),
      quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3) = x by omega])⟩
  · rintro ⟨a,b⟩
    apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ x)).mpr
    refine ⟨h.blocked.1,h.blocked.2,?_⟩
    intro g
    exact (gate_cases g).elim (fun e => a e.2) (fun e => b e.2)

/-- Three nested rows of the Boolean rule collapse to one row. -/
theorem Patch.diagonal (h : Patch r x (k+5)) : Z x ↔ Z (x/6) := by
  rw [h.nor,h.half.nor,h.third.nor,h.half.half.nor,h.half.third.nor,h.third.third.nor,
    show x/3/2 = x/2/3 by omega,h.half.third.nor,show x/6 = x/2/3 by omega,
    h.half.third.nor,show x/2/2/3 = x/2/3/2 by omega,show x/3/3/2 = x/2/3/3 by omega]
  grind

/-- On the halving axis, a hit is exactly a gap between two misses. -/
theorem Patch.half_axis (h : Patch r x (k+5)) :
    Z (x/2) ↔ ¬ Z x ∧ ¬ Z (x/4) := by
  rw [h.half.nor,show x/2/2 = x/4 by omega,show x/2/3 = x/6 by omega,← h.diagonal]
  exact and_comm

theorem Patch.third_axis (h : Patch r x (k+5)) :
    Z (x/3) ↔ ¬ Z x ∧ ¬ Z (x/9) := by
  rw [h.third.nor,show x/3/3 = x/9 by omega,show x/3/2 = x/6 by omega,← h.diagonal]

/-- After a hit, either the second or the third iterate is the next
hit. Exactly one of these two positions can be a hit. -/
theorem Patch.spacing (h : Patch r x (k+6)) (hx : Z x) :
    (Z (x/4) ↔ ¬ Z (x/8)) ∧ (Z (x/9) ↔ ¬ Z (x/27)) := by
  obtain ⟨two,three⟩ := h.nor.mp hx
  constructor
  · simpa only [show x/2/2 = x/4 by omega,show x/2/4 = x/8 by omega,
      and_iff_right two] using h.half.half_axis
  · simpa only [show x/3/3 = x/9 by omega,show x/3/9 = x/27 by omega,
      and_iff_right three] using h.third.third_axis

end IMark.Long.Neighbours23
