import IMark.Research.GrowthCorner
import IMark.Research.GrowthLadder23

/-!
# One zero observation per edge in the {2,3} game

The vertical arm samples alternating signs at distance three along
consecutive powers of three. The horizontal arm uses a constant sign
at distance two along powers of two. Each internal vertex has a
nonzero heap on both sides. I+J+2 observations fill (I+1)(J+1)
vertices. Both choices of initial sign give equivalent tests.
-/

namespace IMark.Long.GrowthCorner23

open GrowthCorner GrowthLadder23 GrowthSquare Tracks

def Mark (s : Bool) (n d : Nat) :=
  if s then value 2 3 (n+d) = 0 else value 2 3 (n-d) = 0

def Side (s : Bool) (n : Nat) :=
  if s then value 2 3 (n+1) ≠ 0 else value 2 3 (n-1) ≠ 0

def sign (s : Bool) (j : Nat) := if j%2 = 0 then !s else s

/-- Set s to true for positive offsets along the doubling arm. -/
structure Test (s : Bool) (x I J : Nat) : Prop where
  up : ∀ j, j ≤ J → Mark (sign s (J-j)) (place (6*x) 0 j) 3
  across : ∀ i, i ≤ I → Mark s (place (6*x) (i+1) J) 2

variable {x n i j I J c : Nat} {s : Bool}

theorem two (hn : 2 ≤ n) (h : Mark s (2*n) 2) : Side (!s) (2*n) ∧ Side s n := by
  cases s <;> simp only [Mark,Side,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_false,ite_true] at h ⊢
  · constructor
    · rw [show 2*n+1=2*n-2+3 by omega]
      exact add_v_ne (by decide) h
    apply quotient_ne (.inl rfl) (by omega)
    rwa [show 2*(n-1)=2*n-2 by omega]
  constructor
  · rw [show 2*n-1=2*n+2-3 by omega]
    exact sub_v_ne (by decide) (by omega) h
  apply quotient_ne (.inl rfl) (by omega)
  rwa [show 2*(n+1)=2*n+2 by omega]

theorem three_side (hn : 3 ≤ n) (h : Mark s n 3) : Side s n := by
  cases s <;> simp only [Mark,Side,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · rw [show n-1=n-3+2 by omega]
    exact add_u_ne (by decide) h
  rw [show n+1=n+3-2 by omega]
  exact sub_u_ne (by decide) (by omega) h

theorem three_down (hn : 2 ≤ n) (h : Mark s (3*n) 3) : Side s n := by
  cases s <;> simp only [Mark,Side,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · apply quotient_ne (.inr rfl) (by omega)
    rwa [show 3*(n-1)=3*n-3 by omega]
  apply quotient_ne (.inr rfl) (by omega)
  rwa [show 3*(n+1)=3*n+3 by omega]

private theorem turn (a : Side s n) (b : Side (!s) n) : Quiet n := by
  cases s
  · exact ⟨a,b⟩
  exact ⟨b,a⟩

private theorem aligned (hx : 0 < x) (i j : Nat) :
    6 ≤ place (6*x) i j ∧ 6 ∣ place (6*x) i j := by
  exact ⟨Nat.le_trans (by omega : 6 ≤ 6*x)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))),
    Nat.dvd_mul_left_of_dvd (by omega : 6 ∣ 6*x) _⟩

private theorem alternate (s : Bool) (h : j < J) :
    sign s (J-(j+1)) = !sign s (J-j) := by
  unfold sign
  split <;> split <;> simp <;> omega

theorem Test.arms (hx : 0 < x) (h : Test s x I J) : Arms Left (6*x) I J := by
  have up (j : Nat) (hj : j ≤ J) : Left (place (6*x) 0 j) := by
    obtain ⟨big,dvd⟩ := aligned hx 0 j
    apply Quiet.left big dvd
    apply turn (three_side (by omega) (h.up j hj))
    by_cases eq : j=J
    · subst j
      have first := h.across 0 (by omega)
      rw [up_two] at first
      simpa [sign] using (two (by omega) first).2
    have more := h.up (j+1) (by omega)
    rw [up_three,alternate s (by omega : j < J)] at more
    exact three_down (by omega) more
  refine ⟨up,?_⟩
  intro i hi
  cases i with
  | zero => exact up J (Nat.le_refl _)
  | succ i =>
    obtain ⟨big,dvd⟩ := aligned hx (i+1) J
    have hl := (aligned hx i J).1
    apply Quiet.left big dvd
    have a := h.across i (by omega)
    have b := h.across (i+1) hi
    rw [up_two] at b
    apply turn (two (by omega) b).2
    rw [up_two] at a ⊢
    exact (two (by omega) a).1

theorem Test.filled (hx : 0 < x) (h : Test s x I J) (hi : i ≤ I) (hj : j ≤ J) :
    Left (place (6*x) i j) :=
  (h.arms hx).fill rule (by omega) (by omega) hi _ hj

theorem Test.lower (hx : 2 ≤ x) (h : Test s x I J) (bound : PaperBound 2 3 c) :
    5*((cost I J-2)/2)+3 ≤ c :=
  (h.arms (by omega)).lower rule (.inr ⟨rfl,rfl⟩) (by omega) (by omega) bound

theorem Test.weight (hx : 0 < x) (h : Test s x I J) :
    cost I J ≤ 2*OffsetGrid.weight 2 3 (place (6*x) I J)+1 :=
  (h.arms hx).weight rule (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)

/-- Both signs work simultaneously, beyond any prescribed cutoff. -/
theorem tests (h : OffsetGrid.Unbounded 2 3) (I J R : Nat) :
    ∃ x, R < x ∧ ∀ s, Test s x I J := by
  let L := 30*(2^(I+1)*3^J)+3
  obtain ⟨a,ha,f⟩ := ordinary_square (.inr ⟨rfl,rfl⟩) h (I+J+2) L R
  have marks {i j : Nat} (hi : i ≤ I+1) (hj : j ≤ J)
      (s : Bool) {k : Nat} (hk : k=2 ∨ k=3) : Mark s (place (6*(a+5)) i j) k := by
    let d := 2^i*3^j
    have small : d ≤ 2^(I+1)*3^J := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right (by decide) hj)
    have big : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have sample := f (i+1) (j+1) (by omega) (by omega)
    have eq : place (6*(a+5)) i j = place a (i+1) (j+1)+30*d := by
      rw [up_two,up_three]
      change d*(6*(a+5))=2*(3*(d*a))+30*d
      rw [Nat.mul_add 6,Nat.mul_add d,Nat.mul_left_comm d 6,Nat.mul_comm d (6*5)]
      omega
    unfold L at sample
    unfold Mark
    rw [eq]
    split
    · rw [Nat.add_assoc]
      exact (sample _ (by omega)).mpr (by omega)
    rw [Nat.add_sub_assoc (by omega)]
    exact (sample _ (by omega)).mpr (by omega)
  refine ⟨a+5,by omega,fun s => ⟨?_,?_⟩⟩
  · exact fun _ hj => marks (by omega) hj _ (.inr rfl)
  exact fun _ hi => marks (by omega) (Nat.le_refl _) _ (.inl rfl)

/-- A fixed sign on the horizontal arm suffices. -/
theorem test_iff (s : Bool) :
    (∀ k, ∃ x, 0 < x ∧ Test s x k k) ↔ OffsetGrid.Unbounded 2 3 := by
  constructor
  · intro all k
    obtain ⟨x,hx,q⟩ := all (k+1)
    have w := q.weight hx
    have a := Nat.lt_pow_self (n := k+1) (a := 2) (by decide)
    have b := Nat.lt_pow_self (n := k+1) (a := 3) (by decide)
    unfold cost at w
    exact ⟨place (6*x) (k+1) (k+1),by omega⟩
  intro h k
  obtain ⟨x,hx,q⟩ := tests h k k 0
  exact ⟨x,hx,q s⟩

end IMark.Long.GrowthCorner23
