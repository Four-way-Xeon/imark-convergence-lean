import IMark.Research.RaySlope

/-!
# One interval count decides a proposed finite slope

For n above an explicit threshold depending on p, count the losing
heaps in [120n-s, 120·3^10 n-s), where s is 1 or 6. The raw deficit
is exactly 10q if the true slope is q ≤ p, and exceeds 10p otherwise.
The same interval therefore handles all candidates up to p.
-/

namespace IMark.Long.OutcomeLoss

open Rank Cascade Density PhaseDensity Direction

variable {u v n p q s k : Nat}

def blockStart (u n : Nat) := 120*n - (if u = 1 then 1 else 6)
def blockLength (n : Nat) := 59048*(120*n)
def blockCount (u v n : Nat) := count u v (blockStart u n) (blockLength n)

/-- Ten consecutive ternary steps fit in one test interval. -/
def blockThreshold (u p : Nat) := 3^(windowCost u*(10*p+8)+3002)

private theorem telescope (s : Nat) (hs : s ≤ 120*n)
    (step : ∀ m, n ≤ m → 5*count u v (120*m-s) (240*m)+q = 480*m)
    (j : Nat) :
    5*count u v (120*n-s) ((3^j-1)*(120*n))+j*q = 2*((3^j-1)*(120*n)) := by
  induction j generalizing n with
  | zero => simp [count,total]
  | succ j ih =>
    have h₁ := step n (Nat.le_refl _)
    have h₂ := ih (n := 3*n) (by omega) (fun m hm => step m (by omega))
    have pos : 0 < 3^j := Nat.pow_pos (by decide)
    have shape : (3^(j+1)-1)*(120*n) = 240*n + (3^j-1)*(120*(3*n)) := by
      rw [show 3^(j+1)-1 = 2+(3^j-1)*3 by rw [Nat.pow_succ]; omega, Nat.add_mul,
        Nat.mul_assoc (3^j-1),Nat.mul_left_comm 3 120]
      omega
    unfold count at h₁ h₂ ⊢
    rw [shape,total_add,show 120*n-s+240*n = 120*(3*n)-s by omega,Nat.succ_mul j q]
    omega

private theorem exact14 {b : Nat} (h : Phase14.Tail.Law b) (hn : 4*b ≤ n) :
    ∃ q, Linear 1 4 q ∧ 5*blockCount 1 4 n + 10*q = 2*blockLength n := by
  have pos := h.pos
  refine ⟨_,rate14 h,telescope 1 (by omega) ?_ 10⟩
  intro m hm
  have step := h.exact (n := 24*m) (by omega)
  rw [show 5*(24*m) = 120*m by omega,show 10*(24*m) = 240*m by omega] at step
  omega

private theorem exact23 {b : Nat} (h : Rays.Law b) (hn : 4*b ≤ n) :
    ∃ q, Linear 2 3 q ∧ 5*blockCount 2 3 n + 10*q = 2*blockLength n := by
  have pos := h.pos
  refine ⟨_,rate23 h,telescope 6 (by omega) ?_ 10⟩
  intro m hm
  have step := RayCounts.exact_count h (n := m) (by omega)
  omega

set_option exponentiation.threshold 3002 in
private theorem bounds (hn : blockThreshold u p ≤ n) :
    3^(windowCost u*(10*p+8)) ≤ blockStart u n ∧
    4*(3^3000*3^(shellCost u*(10*p+8))) ≤ n := by
  have le : 3^(windowCost u*(10*p+8)) ≤ n := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_right _ 3002)) hn
  have pos := Nat.pow_pos (n := windowCost u*(10*p+8)) (by decide : 0 < 3)
  refine ⟨by unfold blockStart; split <;> omega, Nat.le_trans ?_ hn⟩
  rw [← Nat.pow_add]
  have small : 4 ≤ 3^2 := by decide
  apply Nat.le_trans (Nat.mul_le_mul_right _ small)
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold windowCost
  rw [Nat.add_mul]
  omega

private theorem measured_block (g : Star u v) (N : Nat) (hN : 1 ≤ N)
    (h : ∀ x, N ≤ x → 5 ∣ x → value u v x ≠ 0)
    (hn : 4*(3^3000*N) ≤ n) :
    ∃ q, Linear u v q ∧ 5*blockCount u v n + 10*q = 2*blockLength n := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exact14 (Phase14.Tail.classify_at N h)
      (Nat.le_trans (Nat.mul_le_mul_left 4 (Phase14.Tail.tailStart_le N hN)) hn)
  exact exact23 (Rays.classify_at N h)
    (Nat.le_trans (Nat.mul_le_mul_left 4 (Rays.tailStart_le N hN)) hn)

private theorem alternative (g : Star u v) (hn : blockThreshold u p ≤ n) :
    (5*blockCount u v n + 10*p < 2*blockLength n ∧
      ∀ q, q ≤ p → ¬ Linear u v q) ∨
    ∃ q, Linear u v q ∧ 5*blockCount u v n + 10*q = 2*blockLength n := by
  obtain ⟨low,high⟩ := bounds hn
  by_cases hit : Trigger u v (10*p+8)
  · left
    have room : 41484*blockStart u n ≤ blockLength n := by
      unfold blockStart blockLength
      split <;> omega
    have many := deficit_of_trigger g hit (by omega) low room
    have upper := deficit_upper g (blockStart u n) (blockLength n)
    refine ⟨by unfold blockCount; omega,?_⟩
    intro q le lin
    obtain ⟨x,hx,hd,hz⟩ := hit
    have small : slopeCutoff u q ≤ 3^(shellCost u*(10*p+8)) :=
      Nat.pow_le_pow_right (by decide : 0 < 3)
        (Nat.mul_le_mul_left _ (show 10*q+1 ≤ 10*p+8 by omega))
    exact lin.no_centers g x (Nat.le_trans small hx) hd hz
  exact .inr (measured_block g _ (Nat.pow_pos (by decide))
    (fun x l d e => hit ⟨x,l,d,e⟩) high)

/-- For every candidate q up to p the same count gives an exact test.
No additional test on multiples of five is necessary. -/
theorem block_iff (g : Star u v) (hn : blockThreshold u p ≤ n) (le : q ≤ p) :
    5*blockCount u v n + 10*q = 2*blockLength n ↔ Linear u v q := by
  rcases alternative g hn with ⟨high,no⟩|⟨r,hr,eq⟩
  · exact iff_of_false (by omega) (no q le)
  constructor
  · intro hit
    exact (show r = q by omega) ▸ hr
  intro h
  rwa [unique h hr]

/-- The strict excess case excludes every finite slope at most p. -/
theorem block_above_iff (g : Star u v) (hn : blockThreshold u p ≤ n) :
    5*blockCount u v n + 10*p < 2*blockLength n ↔ slopeThrough u v p = none := by
  rw [slopeThrough_none g]
  constructor
  · intro high q le h
    have := (block_iff g hn le).mpr h
    omega
  intro no
  rcases alternative g hn with ⟨high,_⟩|⟨r,hr,eq⟩
  · exact high
  have : p < r := Nat.lt_of_not_ge (fun le => no r le hr)
  omega

/-- One specified interval per proposed slope, with no density
limit and no guesses in the test itself. -/
theorem pointwise_iff_blocks (g : Star u v) :
    Pointwise u v ↔ ∀ p, 5*blockCount u v (blockThreshold u p) + 10*p <
      2*blockLength (blockThreshold u p) := by
  constructor
  · intro hp p
    rw [block_above_iff g (Nat.le_refl _),slopeThrough_none g]
    exact fun _ _ lin => lin.excludes (superlog g hp)
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨p,_,h⟩ := linear_of_failure g fail
  have := (block_iff g (Nat.le_refl _) (Nat.le_refl p)).mpr h
  exact Nat.ne_of_lt (all p) this

end IMark.Long.OutcomeLoss
