import IMark.Research.RayMultiplicity
import IMark.Research.RankWeightCost
import IMark.Research.RaySlope

/-!
# A shorter finite test for bounded logarithmic slopes

A centre beyond the threshold supplies p+1 samples, exceeding the
capacity of every finite slope at most p. In the other direction,
absence of centres yields a linear threshold for the ray law. The two
tests together query only heaps at most 3^(d*(p+1)+57), with d equal
to 92 or 186. These bounds still grow too fast for large inputs.
-/

namespace IMark.Long.OutcomeLoss.SlopeBudget

open Cascade Rank Density Mantissa OffsetGrid

variable {u v p q N x : Nat}

def coefficient (u : Nat) : Nat := if u = 1 then 92 else 186

def cutoff (u p : Nat) := 3^(coefficient u*(p+1)+41)

private theorem enough (C k : Nat) :
    5*source (rate C^k) ≤ 3^(2*(C+1)*k+41) := by
  let e := (C+1)*k
  have eq : 5*source (rate C^k) = 20000000000000000000 * 3^(e+e) := by
    unfold source rate e
    rw [← Nat.pow_mul,Nat.pow_add,
      show 20000000000000000000 = 5*(1000000000000000000*(2*2)) by decide]
    ac_rfl
  rw [eq,show 2*(C+1)*k+41 = 41+(e+e) by unfold e; rw [Nat.mul_assoc];omega,
    Nat.pow_add 3 41]
  exact Nat.mul_le_mul_right _ (by decide +kernel)

/-- A single sufficiently late losing centre excludes a whole range of
candidate slopes. Its location does not depend on the additive error. -/
theorem no_centers (g : Star u v) (lin : Linear u v q) (le : q ≤ p)
    (hx : cutoff u p ≤ x) (hd : 5 ∣ x) : value u v x ≠ 0 := by
  intro hit
  obtain ⟨m,rfl⟩ := hd
  have supplies : ∃ C, coefficient u = 2*(C+1) ∧ Supply (center u v) C := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨45,rfl,supply14⟩
    exact ⟨92,rfl,supply23⟩
  obtain ⟨C,eq,step⟩ := supplies
  unfold cutoff at hx
  rw [eq] at hx
  let D := rate C^(p+1)
  have big : source D ≤ m := by
    have := Nat.le_trans (enough C (p+1)) hx
    unfold D
    omega
  have sz : D ≤ m := by
    have := Nat.le_trans (source_big (D := D) (Nat.pow_pos (rate_pos C))) big
    omega
  have sample := collect step (Nat.succ_pos p) sz hit
  have := size_le_slope g lin big sample
  omega

private theorem tall (hn : 5 ≤ N) (h : ∀ y, N ≤ y → 5 ∣ y → value u v y ≠ 0)
    {k : Nat} (hx : (2*k-1)*N+1 ≤ x) (hd : 5 ∣ x) : k ≤ weight u v x := by
  have low : x ≤ (2*weight u v x+1)*N := by
    apply tail_lower hn _ hd
    intro m hm hit
    exact Nat.le_of_not_gt fun lt => h m (Nat.le_of_lt lt) hm hit
  apply Nat.le_of_not_gt
  intro small
  have := Nat.mul_le_mul_right N (show 2*weight u v x+1 ≤ 2*k-1 by omega)
  omega

def onset (u N : Nat) :=
  if u = 1 then 900*(447*N+1201) else 4*(3999*N+10002)+40

theorem classify14 (hn : 5 ≤ N)
    (h : ∀ x, N ≤ x → 5 ∣ x → value 1 4 x ≠ 0) :
    Phase14.Tail.Law (onset 1 N) := by
  rw [onset,ite_eq_left rfl,show 447*N+1201 = 447*N+1+1200 by omega]
  exact Phase14.Tail.classify_of_height _ (fun _ hx hd => tall hn h hx hd)

theorem classify23 (hn : 5 ≤ N)
    (h : ∀ x, N ≤ x → 5 ∣ x → value 2 3 x ≠ 0) :
    Rays.Law (onset 2 N) := by
  rw [onset,ite_eq_right (by decide : ¬2=1),show 3999*N+10002 = 3999*N+1+10001 by omega]
  exact Rays.classify_of_height _ (fun _ hx hd => tall hn h hx hd)

private theorem large (u p : Nat) : 5 ≤ cutoff u p := by
  unfold cutoff
  exact Nat.le_trans (by decide : 5 ≤ 3^2)
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))

theorem measured (g : Star u v) (hn : 5 ≤ N) (h : Stars.five u v N = false) :
    Linear u v (measure u v (onset u N)) := by
  have empty (x) (hx : N ≤ x) (hd : 5 ∣ x) (hz : value u v x = 0) : False :=
    Bool.false_ne_true (h.symm.trans ((Stars.five_iff g _).mpr ⟨x,hx,hd,hz⟩))
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact measured14 (classify14 hn empty)
  exact measured23 (classify23 hn empty)

/-- The first factor bounds the exclusive end of the counting interval.
The centre scan uses the smaller inclusive endpoint `Stars.horizon`. -/
theorem query_bounds (u p : Nat) :
    let N := cutoff u p
    let bound := 3^(coefficient u*(p+1)+57)
    (if u = 1 then 30 else 1440)*onset u N ≤ bound ∧ Stars.horizon u N ≤ bound := by
  have hn := large u p
  have eq : 3^(coefficient u*(p+1)+57) = 43046721 * cutoff u p := by
    rw [show coefficient u*(p+1)+57 = 16+(coefficient u*(p+1)+41) by omega, Nat.pow_add]
    rfl
  dsimp only
  rw [eq]
  unfold onset Stars.horizon
  split <;> omega

/-- Read the finite slope if it is at most p. The preliminary rejection
saves both large scans for inputs below the unconditional minimum. -/
def readThrough (u v p : Nat) : Option Nat :=
  if p < minimum u then none else
    let N := cutoff u p
    if Stars.five u v N then none else
      let q := measure u v (onset u N)
      if q ≤ p then some q else none

theorem readThrough_iff (g : Star u v) :
    readThrough u v p = some q ↔ q ≤ p ∧ Linear u v q := by
  unfold readThrough
  dsimp only
  split
  · rename_i low
    refine ⟨by simp,?_⟩
    rintro ⟨hle,lin⟩
    have := (lin.restrictions g).1
    omega
  split
  · rename_i hit
    refine ⟨by simp,?_⟩
    rintro ⟨hle,lin⟩
    obtain ⟨x,hx,hd,hz⟩ := (Stars.five_iff g _).mp hit
    exact False.elim (no_centers g lin hle hx hd hz)
  rename_i empty
  have lin := measured g (large _ _) (Bool.eq_false_iff.mpr empty)
  split
  · rename_i small
    constructor
    · intro eq
      cases eq
      exact ⟨small,lin⟩
    rintro ⟨_,h⟩
    exact congrArg some (unique lin h)
  rename_i over
  refine ⟨by simp,?_⟩
  rintro ⟨le,h⟩
  exact False.elim (over (Nat.le_trans (Nat.le_of_eq (unique lin h)) le))

/-- This is the same mathematical decision as the original procedure. -/
theorem readThrough_eq (g : Star u v) :
    readThrough u v p = slopeThrough u v p := by
  cases eq : slopeThrough u v p with
  | some q => exact (readThrough_iff g).mpr ((slopeThrough_iff g).mp eq)
  | none =>
    cases h : readThrough u v p with
    | none => rfl
    | some q =>
      have e := (slopeThrough_iff g).mpr ((readThrough_iff g).mp h)
      rw [eq] at e
      contradiction

end IMark.Long.OutcomeLoss.SlopeBudget
