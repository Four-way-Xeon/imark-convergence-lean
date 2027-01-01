import IMark.Research.GrowthLadder

/-!
# Filling a rectangle from two arms of a multiplicative path

Suppose P(n) and P(6n) imply P(2n). This permits swapping adjacent
steps 3,2 to 2,3. A prefix with J triple steps followed by a suffix
with I double steps therefore contains enough data to fill a rectangle
of sides I+1 and J+1. Both portions may contain steps of the other kind.
-/

namespace IMark.Long.GrowthCorner

open GrowthLadder GrowthSquare OffsetGrid

variable {u v x i j a b I J c : Nat} {P : Nat → Prop}

private theorem large (hx : 3 ≤ x) (i j : Nat) : 3 ≤ place x i j :=
  Nat.le_trans hx (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))

private theorem aligned3 (hd : 3 ∣ x) (i j : Nat) : 3 ∣ place x i j :=
  Nat.dvd_mul_left_of_dvd hd _

private theorem push (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x)
    (h : ∀ j, j ≤ J → P (place x i j)) (e : P (place x (i+1) J)) :
    ∀ j, j ≤ J → P (place x (i+1) j) := by
  induction J with
  | zero =>
    intro j hj
    rwa [show j=0 by omega]
  | succ n ih =>
    intro j hj
    by_cases eq : j=n+1
    · rwa [eq]
    apply ih (fun t ht => h t (by omega)) _ j (by omega)
    rw [up_two]
    apply r.step _ (large hx _ _) (aligned3 hd _ _) (h n (by omega))
    rw [up_two,up_three] at e
    rwa [show 6*place x i n = 2*(3*place x i n) by omega]

/-- A path of marked vertices with i double and j triple steps. -/
inductive Path (P : Nat → Prop) (x : Nat) : Nat → Nat → Prop where
  | start (h : P x) : Path P x 0 0
  | double {i j : Nat} (h : Path P x i j) (stop : P (place x (i+1) j)) : Path P x (i+1) j
  | triple {i j : Nat} (h : Path P x i j) (stop : P (place x i (j+1))) : Path P x i (j+1)

theorem Path.column (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x) (h : Path P x I J) :
    ∀ j, j ≤ J → P (place x I j) := by
  induction h with
  | start h =>
    intro j hj
    simpa [place,show j=0 by omega] using h
  | double _ stop ih => exact push r hx hd ih stop
  | @triple i b _ stop ih =>
    intro j hj
    by_cases e : j=b+1
    · rwa [e]
    exact ih j (by omega)

theorem Path.row (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x) (h : Path P x I J) :
    ∀ i, i ≤ I → P (place x i 0) := by
  induction h with
  | start h =>
    intro i hi
    simpa [place,show i=0 by omega] using h
  | @double a j h stop ih =>
    intro i hi
    by_cases e : i=a+1
    · rw [e]
      exact (h.double stop).column r hx hd 0 (Nat.zero_le _)
    exact ih i (by omega)
  | triple _ _ ih => exact ih

structure Arms (P : Nat → Prop) (x I J : Nat) : Prop where
  vertical : ∀ j, j ≤ J → P (place x 0 j)
  horizontal : ∀ i, i ≤ I → P (place x i J)

theorem arms_of_paths (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x)
    (h : Path P x a J) (k : Path P (place x a J) I b) :
    Arms P (place x a 0) I J := by
  constructor
  · intro j hj
    have eq : place (place x a 0) 0 j = place x a j := by
      simp only [place,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
      ac_rfl
    rw [eq]
    exact h.column r hx hd j hj
  intro i hi
  have eq : place (place x a 0) i J = place (place x a J) i 0 := by
    simp only [place,Nat.pow_zero,Nat.mul_one]
    ac_rfl
  rw [eq]
  exact k.row r (large hx _ _) (aligned3 hd _ _) i hi

theorem Arms.fill (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x) (h : Arms P x I J)
    (hi : i ≤ I) : ∀ j, j ≤ J → P (place x i j) := by
  induction i with
  | zero => exact h.vertical
  | succ i ih => exact push r hx hd (ih (by omega)) (h.horizontal _ hi)

/-- Twice the weight plus one. The exact exit costs in the two directions
are 2^(I+2)−1 and 3^(J+1), respectively. -/
def cost (I J : Nat) := min (4*2^I-1) (3*3^J)

theorem Arms.weight (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x) (h : Arms P x I J)
    (hi : i ≤ I) (hj : j ≤ J) :
    cost i j ≤ 2*OffsetGrid.weight u v (place x i j)+1 := by
  have nz (a b : Nat) (ha : a ≤ I) (hb : b ≤ J) : value u v (place x a b) ≠ 0 :=
    r.live _ (large hx a b) (aligned3 hd a b) (h.fill r hx hd ha _ hb)
  unfold cost
  induction j generalizing i with
  | zero =>
    have := weight_pos.mpr (nz _ _ hi hj)
    rw [Nat.pow_zero]
    omega
  | succ j ih =>
    induction i with
    | zero =>
      have := weight_pos.mpr (nz _ _ hi hj)
      rw [Nat.pow_zero]
      omega
    | succ i prev =>
      have p := prev (by omega)
      have q := ih hi (by omega)
      have h₂ := up_two x i (j+1)
      have h₃ := up_three x (i+1) j
      rw [weight_eq (nz _ _ hi hj),half_exact (by omega),third_exact (by omega),
        show place x (i+1) (j+1)/2=place x i (j+1) by omega,
        show place x (i+1) (j+1)/3=place x (i+1) j by omega]
      rw [Nat.pow_succ 2 i] at q
      rw [Nat.pow_succ 3 j] at p
      rw [Nat.pow_succ 2 i,Nat.pow_succ 3 j]
      omega

theorem Arms.lower (r : Rule u v P) (g : Rank.Star u v)
    (hx : 12 ≤ x) (hd : 3 ∣ x) (h : Arms P x I J) (bound : PaperBound u v c) :
    5*((cost I J-2)/2)+v ≤ c := by
  have w := h.weight r (by omega) hd (Nat.le_refl _) (Nat.le_refl _)
  have hv : v ≤ 4 := by unfold Rank.Star at g;omega
  have size : 5*((cost I J-2)/2)+v ≤ place x I J+1 := by
    have ht : 0 < 2^I := Nat.pow_pos (by decide)
    have a := Nat.mul_le_mul_left (2^I)
      (Nat.le_trans hx (Nat.le_mul_of_pos_left x (Nat.pow_pos (n := J) (by decide : 0 < 3))))
    unfold cost place
    rw [Nat.mul_assoc]
    omega
  have base : 3 ≤ cost I J := by
    have a : 0 < 2^I := Nat.pow_pos (by decide)
    have b : 0 < 3^J := Nat.pow_pos (by decide)
    unfold cost
    omega
  rw [Nat.mul_comm 5] at size ⊢
  exact OffsetGrid.bound g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega) bound (by omega) size

end IMark.Long.GrowthCorner
