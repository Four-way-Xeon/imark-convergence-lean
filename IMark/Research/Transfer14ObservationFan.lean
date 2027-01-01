import IMark.Research.Transfer14ObservationLeft
import IMark.Research.Transfer14ObservationAutomatic
import IMark.Research.GrowthSquare

/-!
# From one left neighbour to a checkerboard

At a marked vertex a left hit spreads to the two adjacent positions
one column to the left. Iteration fills one parity class of an entire
square. The forced central hits fill the other class. Consequently,
large marked rectangles admit arbitrarily large squares of one fixed
type, either quiet or alternating. Both types retain every prescribed
finite prefix of the positive opening.
-/

namespace IMark.Long.Rank.Observation.Left

open GrowthSquare (place pos up_two up_three)

variable {x n i j k p q r s L : Nat}

structure Board (x n : Nat) : Prop where
  positive : 0 < x
  mark : ∀ i j, i ≤ n → j ≤ n → A (place x i j)

private theorem twice (x i j : Nat) : place x (i+1) j / 2 = place x i j := by
  rw [up_two]
  omega

private theorem thrice (x i j : Nat) : place x i (j+1) / 3 = place x i j := by
  rw [up_three]
  omega

private theorem aligned (h : 0 < x) (a : 4 ≤ i) (b : 1 ≤ j) :
    48 ≤ place x i j ∧ 48 ∣ place x i j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Nat.add_comm 4,Nat.add_comm 1,up_two,up_two,up_two,up_two,up_three]
  have := pos h d e
  omega

private theorem Board.step (h : Board x n) (il : 3 ≤ i) (ih : i+1 ≤ n) (jh : j+1 ≤ n)
    (z : D (place x (i+1) (j+1))) : D (place x i j) ∧ Z (place x i (j+1)) := by
  have d := aligned h.positive (show 4 ≤ i+1 by omega) (show 1 ≤ j+1 by omega)
  have a := h.mark _ _ ih jh
  have b : A (place x (i+1) (j+1) / 2) := by
    rw [twice]
    exact h.mark i _ (by omega) jh
  refine ⟨?_,?_⟩
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le il
    rw [Nat.add_comm 3] at *
    have m := forward d.1 d.2 a b
      (by rw [show ∀ t : Nat, t/4 = t/2/2 by omega,twice,twice]
          exact h.mark _ _ (by omega) jh)
      (by rw [show ∀ t : Nat, t/8 = t/2/2/2 by omega,twice,twice,twice]
          exact h.mark _ _ (by omega) jh) z
    rwa [show ∀ t : Nat, t/6 = t/2/3 by omega,twice,thrice] at m
  · have m := (left (by omega) (by omega) a b z).2
    rwa [twice] at m

private theorem Board.up (h : Board x n) (il : 3 ≤ i) (ih : i+1 ≤ n) (jh : j+1 ≤ n)
    (z : D (place x (i+1) j)) : D (place x i (j+1)) := by
  have d := aligned h.positive (show 4 ≤ i+1 by omega) (show 1 ≤ j+1 by omega)
  have m := backward (by omega) (by omega) (h.mark _ _ ih jh) (by rwa [thrice])
  rwa [twice] at m

/-- p downward and q upward moves. The signed horizontal and vertical
displacements have equal parity, so exactly one colour is reachable. -/
theorem Board.ray (h : Board x n) (il : 3 ≤ i) (ih : i+p+q ≤ n) (jh : j+p+q ≤ n)
    (z : D (place x (i+p+q) (j+p))) : D (place x i (j+q)) := by
  induction p with
  | succ p rec =>
    rw [show i+(p+1)+q = i+p+q+1 by omega, Nat.add_succ j p] at z
    exact rec (by omega) (by omega) (h.step (by omega) (by omega) (by omega) z).1
  | zero =>
    simp only [Nat.add_zero] at *
    induction q generalizing j with
    | zero => exact z
    | succ q rec =>
      rw [show j+(q+1) = j+1+q by omega]
      exact rec (by omega) (by omega) (h.up (by omega) (by omega) (by omega) z)

private theorem Board.inside (h : Board x (5*k+10)) (hr : r ≤ k) (hs : s ≤ k)
    (z : D (place x (3*k+8+r) (2*k+5+s))) (hi : i ≤ k+1) (hj : j ≤ k)
    (par : (i+j)%2 = 0) : D (place x (6+r+i) (k+5+s+j)) := by
  let p := (4*k+2-(i+j))/2
  let q := (2*k+2+j-i)/2
  let t := 2*k+5+s-p
  have a : 6+r+i+p+q = 3*k+8+r := by unfold p q; omega
  have b : t+p = 2*k+5+s := by unfold t p; omega
  have c : t+q = k+5+s+j := by unfold t p q; omega
  rw [← c]
  exact h.ray (p := p) (by omega) (by omega) (by unfold q; omega) (by rwa [a,b])

/-- A single hit high enough inside the board fixes both centre and
left neighbour in every cell of a smaller square. -/
theorem Board.checker (h : Board x (5*k+10)) (hr : r ≤ k) (hs : s ≤ k)
    (z : D (place x (3*k+8+r) (2*k+5+s))) (hi : i ≤ k) (hj : j ≤ k) :
    (D (place x (6+r+i) (k+5+s+j)) ↔ (i+j)%2 = 0) ∧
    (Z (place x (6+r+i) (k+5+s+j)) ↔ (i+j)%2 = 1) := by
  let y := place x (6+r+i) (k+5+s+j)
  have e : 1 ≤ y := pos h.positive _ _
  have dis : Z y → ¬ D y := fun c => IMark.Long.Tracks.sub_u_ne (by decide) e c
  by_cases par : (i+j)%2 = 0
  · have l := h.inside hr hs z (Nat.le.step hi) hj par
    exact ⟨iff_of_true l par,iff_of_false (fun c => dis c l) (by omega)⟩
  have m := h.inside hr hs z (Nat.succ_le_succ hi) hj (by omega)
  rw [Nat.add_succ,show k+5+s+j = k+4+s+j+1 by omega] at m
  have c := (h.step (by omega) (by omega) (by omega) m).2
  rw [show k+4+s+j+1 = k+5+s+j by omega] at c
  exact ⟨iff_of_false (dis c) par,iff_of_true c (by omega)⟩

/-- Quiet squares have no left hits. Alternating squares have a left hit
at the even cells and a central hit at the odd cells. -/
def Pattern (alternating : Bool) (x i j : Nat) : Prop :=
  if alternating then
    (D (place x i j) ↔ (i+j)%2 = 0) ∧ (Z (place x i j) ↔ (i+j)%2 = 1)
  else ¬ D (place x i j)

def Sample (alternating : Bool) (x k : Nat) : Prop :=
  k < x ∧ ∀ i j, i ≤ k → j ≤ k →
    Prefix 1 4 (place x i j) (k+2) ∧ Pattern alternating x i j

def Family (alternating : Bool) : Prop := ∀ k, ∃ x, Sample alternating x k

private theorem moved (x i j r s : Nat) :
    place (place x i j) r s = place x (i+r) (j+s) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

private theorem marked (h : Prefix 1 4 x (k+2)) : A x :=
  (h 2 (by decide) (by omega)).mpr (by decide +kernel)

private theorem exists_sample (h : Deep 1 4) (k : Nat) : ∃ b x, Sample b x k := by
  obtain ⟨x,hx,w⟩ := h.prefixes (.inl ⟨rfl,rfl⟩) (k+2) (5*k+10) k
  change ∀ i j, i ≤ 5*k+10 → j ≤ 5*k+10 → Prefix 1 4 (place x i j) (k+2) at w
  have board : Board x (5*k+10) :=
    ⟨by omega,fun _ _ a b => marked (w _ _ a b)⟩
  have late (i j : Nat) : k < place x i j := Nat.lt_of_lt_of_le hx
    (Nat.le_mul_of_pos_left x (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  by_cases hit : ∃ r s, r ≤ k ∧ s ≤ k ∧ D (place x (3*k+8+r) (2*k+5+s))
  · obtain ⟨r,s,hr,hs,d⟩ := hit
    refine ⟨true,_,late (6+r) (k+5+s),?_⟩
    intro i j hi hj
    simp only [Pattern,ite_true,moved]
    exact ⟨w _ _ (by omega) (by omega),board.checker hr hs d hi hj⟩
  refine ⟨false,_,late (3*k+8) (2*k+5),?_⟩
  intro i j hi hj
  simp only [Pattern,Bool.false_eq_true,ite_false,moved]
  exact ⟨w _ _ (by omega) (by omega),fun d => hit ⟨i,j,hi,hj,d⟩⟩

theorem Sample.trim {b : Bool} (h : Sample b x k) (le : L ≤ k) : Sample b x L := by
  refine ⟨Nat.lt_of_le_of_lt le h.1,?_⟩
  intro i j hi hj
  obtain ⟨p,s⟩ := h.2 i j (by omega) (by omega)
  exact ⟨fun t ht lt => p t ht (by omega),s⟩

theorem Family.deep {b : Bool} (h : Family b) : Deep 1 4 := by
  intro k
  obtain ⟨x,hx,m⟩ := h (k+1)
  refine ⟨x,by omega,?_⟩
  intro i j hi hj
  exact marked (m i j hi (by omega)).1

/-- A fixed type works for all side lengths, starting points and positive
opening lengths, since the witness and the prefix length both exceed k. -/
theorem alternatives : Deep 1 4 ↔ Family false ∨ Family true := by
  refine ⟨fun h => ?_,fun h => h.elim Family.deep Family.deep⟩
  by_cases q : Family false
  · exact Or.inl q
  right
  have fail : ∃ m, ¬ ∃ x, Sample false x m := by
    apply Classical.byContradiction
    intro no
    exact q (fun m => Classical.byContradiction fun e => no ⟨m,e⟩)
  obtain ⟨m,bad⟩ := fail
  intro k
  obtain ⟨b,x,s⟩ := exists_sample h (m+k)
  cases b
  · exact False.elim (bad ⟨x,s.trim (by omega)⟩)
  exact ⟨x,s.trim (by omega)⟩

end IMark.Long.Rank.Observation.Left
