import IMark.Research.RaySlopeBudget
import IMark.Research.RaySlopeSingle
import IMark.Research.RayChargeFive

/-!
# Reading the finite slope from a shorter single interval

Use the same block [120n-s, 120·3^10 n-s) as in RaySlopeSingle.
Only the threshold on n changes. In place of 10p+8 individual units,
2p+2 samples each contribute at least five units. If there is no late
centre, the linear height estimates supply the exact count.
-/

namespace IMark.Long.OutcomeLoss.SlopeBudget

open Cascade Rank Density PhaseDensity

variable {u v n b k N p q : Nat}

def threshold (u p : Nat) := 3^(ChargeFive.cost u (2*p+2))

theorem threshold14 (p : Nat) : threshold 1 p = 3^(885*(2*p+2)+5) := rfl
theorem threshold23 (p : Nat) : threshold 2 p = 3^(1731*(2*p+2)+5) := rfl

/-- Each additional ternary shell removes twice the seed count from
the maximum possible count for this alignment. -/
theorem nested14 (h : Phase14.Tail.Law b) (hn : 2*b ≤ n) (j : Nat) :
    count 1 4 (5*n-1) (5*(n*3^j-n)) + j*(2*Phase14.Tail.seeds b) =
      2*(n*3^j-n) := by
  have pos := h.pos
  induction j with
  | zero => simp [count,total]
  | succ j ih =>
    have large : n ≤ n*3^j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have step := h.exact (n := n*3^j) (by omega)
    rw [Nat.pow_succ,← Nat.mul_assoc, Nat.succ_mul j,
      show 5*(n*3^j*3-n) = 5*(n*3^j-n)+10*(n*3^j) by omega]
    unfold count at *
    rw [total_add,show 5*n-1+5*(n*3^j-n) = 5*(n*3^j)-1 by omega]
    omega

private theorem exact_count (g : Star u v) (hN : 5 ≤ N)
    (absent : ∀ x, N ≤ x → 5 ∣ x → value u v x ≠ 0)
    (large : 4*onset u N ≤ n) :
    ∃ q, Linear u v q ∧ 5*blockCount u v n + 10*q = 2*blockLength n := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := classify14 hN absent
    have step := nested14 h (n := 24*n) (by omega) 10
    rw [show 3^10 = 59049 by decide,
      show 5*(24*n*59049-24*n) = blockLength n by unfold blockLength;omega,
      show 5*(24*n)-1 = blockStart 1 n by change 5*(24*n)-1 = 120*n-1;omega] at step
    refine ⟨_,Direction.rate14 h,?_⟩
    unfold blockCount
    unfold blockLength at *
    omega
  have h := classify23 hN absent
  have step := RayCounts.nested h large 10
  rw [show 3^10 = 59049 by decide,
    show 120*(n*59049-n) = blockLength n by unfold blockLength;omega,
    show 120*n-6 = blockStart 2 n by rfl] at step
  refine ⟨_,Direction.rate23 h,?_⟩
  unfold blockCount
  unfold blockLength at *
  omega

private theorem cutoff_large (u p : Nat) : 5 ≤ cutoff u p := by
  unfold cutoff
  exact Nat.le_trans (by decide : 5 ≤ 3^2)
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))

private theorem bounds (g : Star u v) (hn : threshold u p ≤ n) :
    let N := 3^(shellCost u*(2*p+2))
    cutoff u p ≤ N ∧ 4*onset u N ≤ n ∧ threshold u p ≤ blockStart u n := by
  let N := 3^(shellCost u*(2*p+2))
  have low : cutoff u p ≤ N := by
    unfold cutoff N
    apply Nat.pow_le_pow_right (by decide)
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change 92*(p+1)+41 ≤ 875*(2*p+2)
      omega
    change 186*(p+1)+41 ≤ 1721*(2*p+2)
    omega
  have pos := Nat.le_trans (cutoff_large _ _) low
  have eq : threshold u p = 3^(10*(2*p+2)+5)*N := by
    unfold threshold ChargeFive.cost N
    rw [Nat.add_mul,show shellCost u*(2*p+2)+10*(2*p+2)+5 =
      10*(2*p+2)+5+shellCost u*(2*p+2) by omega,Nat.pow_add]
  have high : 4782969*N ≤ threshold u p := by
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 14 ≤ 10*(2*p+2)+5 by omega))
  refine ⟨low,?_,?_⟩
  · change 4*onset u N ≤ n
    unfold onset
    split <;> omega
  unfold blockStart
  split <;> omega

private theorem alternative (g : Star u v) (hn : threshold u p ≤ n) :
    (5*blockCount u v n + 10*p < 2*blockLength n ∧
      ∀ q, q ≤ p → ¬ Linear u v q) ∨
    ∃ q, Linear u v q ∧ 5*blockCount u v n + 10*q = 2*blockLength n := by
  obtain ⟨low,ready,far⟩ := bounds g hn
  by_cases hit : Trigger u v (2*p+2)
  · left
    have room : 59048*blockStart u n ≤ blockLength n := by
      unfold blockStart blockLength
      split <;> omega
    have many := ChargeFive.deficit_of_hit g hit (by omega) far room
    have upper := deficit_upper g (blockStart u n) (blockLength n)
    refine ⟨by unfold blockCount; omega,?_⟩
    intro q le lin
    obtain ⟨x,hx,hd,hz⟩ := hit
    exact no_centers g lin le (Nat.le_trans low hx) hd hz
  exact .inr (exact_count g (Nat.le_trans (cutoff_large _ _) low)
    (fun x l d e => hit ⟨x,l,d,e⟩) ready)

/-- One count reads every candidate up to the supplied bound. -/
theorem block_iff (g : Star u v) (hn : threshold u p ≤ n) (le : q ≤ p) :
    5*blockCount u v n + 10*q = 2*blockLength n ↔ Linear u v q := by
  rcases alternative g hn with ⟨high,no⟩|⟨r,hr,eq⟩
  · exact iff_of_false (by omega) (no q le)
  constructor
  · intro hit
    exact (show r = q by omega) ▸ hr
  intro h
  rwa [unique h hr]

theorem block_above_iff (g : Star u v) (hn : threshold u p ≤ n) :
    5*blockCount u v n + 10*p < 2*blockLength n ↔ readThrough u v p = none := by
  rw [readThrough_eq g,slopeThrough_none g]
  constructor
  · intro high q le h
    have := (block_iff g hn le).mpr h
    omega
  intro no
  rcases alternative g hn with ⟨high,_⟩|⟨r,hr,eq⟩
  · exact high
  have : p < r := Nat.lt_of_not_ge (fun le => no r le hr)
  omega

theorem pointwise_iff_blocks (g : Star u v) :
    Pointwise u v ↔ ∀ p, 5*blockCount u v (threshold u p) + 10*p <
      2*blockLength (threshold u p) := by
  constructor
  · intro pt p
    rw [block_above_iff g (Nat.le_refl _),readThrough_eq g,slopeThrough_none g]
    exact fun _ _ lin => lin.excludes (superlog g pt)
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨p,_,h⟩ := linear_of_failure g fail
  have := (block_iff g (Nat.le_refl _) (Nat.le_refl p)).mpr h
  exact Nat.ne_of_lt (all p) this

end IMark.Long.OutcomeLoss.SlopeBudget
