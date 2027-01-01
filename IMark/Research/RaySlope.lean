import IMark.Research.RaySlopeRead

/-!
# A finite decision procedure for a specified logarithmic slope

The input is an upper bound p. A present value q certifies that q is
the unique finite slope and q ≤ p. An absent result excludes every
finite slope up to p. It makes no decision between larger slopes and
pointwise convergence. The proved search bound is very large.
-/

namespace IMark.Long.OutcomeLoss

open Rank Cascade

variable {u v p q : Nat}

def onset (u N : Nat) : Nat :=
  if u = 1 then Phase14.Tail.tailStart N else Rays.tailStart N

theorem measured_of_empty (g : Star u v) (N : Nat) (h : Stars.five u v N = false) :
    Linear u v (measure u v (onset u N)) := by
  have absent (x) (hx : N ≤ x) (hd : 5 ∣ x) (hz : value u v x = 0) : False :=
    Bool.false_ne_true (h.symm.trans ((Stars.five_iff g _).mpr ⟨x,hx,hd,hz⟩))
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [onset,ite_eq_left rfl]
    exact measured14 (Phase14.Tail.classify_at N absent)
  rw [onset,ite_eq_right (by decide : ¬2=1)]
  exact measured23 (Rays.classify_at N absent)

/-- Search a bounded range of slopes with a single centre test
and at most one additional interval count. -/
def slopeThrough (u v p : Nat) : Option Nat :=
  if p < minimum u then none else
    let N := slopeCutoff u p
    if Stars.five u v N then none else
      let q := measure u v (onset u N)
      if q ≤ p then some q else none

theorem slopeThrough_iff (g : Star u v) :
    slopeThrough u v p = some q ↔ q ≤ p ∧ Linear u v q := by
  unfold slopeThrough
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
    exact False.elim (Bool.false_ne_true ((lin.empty_test g hle).symm.trans hit))
  rename_i empty
  have lin := measured_of_empty g _ (Bool.eq_false_iff.mpr empty)
  split
  · rename_i small
    constructor
    · intro eq
      cases eq
      exact ⟨small,lin⟩
    rintro ⟨_,h⟩
    exact congrArg some (unique lin h)
  rename_i large
  refine ⟨by simp,?_⟩
  rintro ⟨le,h⟩
  exact False.elim (large (Nat.le_trans (Nat.le_of_eq (unique lin h)) le))

theorem slopeThrough_none (g : Star u v) :
    slopeThrough u v p = none ↔ ∀ r, r ≤ p → ¬ Linear u v r := by
  constructor
  · intro he r le h
    have := (slopeThrough_iff g).mpr ⟨le,h⟩
    rw [he] at this
    contradiction
  intro no
  cases eq : slopeThrough u v p with
  | none => rfl
  | some r =>
    obtain ⟨le,h⟩ := (slopeThrough_iff g).mp eq
    exact False.elim (no r le h)

/-- Decide equality to a particular slope, rejecting wrong
congruence classes before the potentially expensive search. -/
def slopeTest (u v p : Nat) : Bool :=
  if p % quantum u = 0 then slopeThrough u v p == some p else false

theorem slopeTest_iff (g : Star u v) : slopeTest u v p = true ↔ Linear u v p := by
  unfold slopeTest
  split
  · rw [beq_iff_eq,slopeThrough_iff g]
    exact and_iff_right (Nat.le_refl _)
  rename_i bad
  exact iff_of_false Bool.false_ne_true (fun h => bad (h.restrictions g).2)

/-- A computable decision procedure. No classical choice enters the code. -/
def decideLinear (g : Star u v) (p : Nat) : Decidable (Linear u v p) :=
  if h : slopeTest u v p = true then isTrue ((slopeTest_iff g).mp h)
  else isFalse (fun e => h ((slopeTest_iff g).mpr e))

set_option exponentiation.threshold 3007 in
/-- Both finite windows lie below a single exponential in p.
The second bound dominates the endpoint of the count in `measure`
in either game. -/
theorem query_bounds (u p : Nat) :
    let N := slopeCutoff u p
    let limit := 3^(shellCost u*(10*p+1)+3007)
    Stars.horizon u N ≤ limit ∧ 1440*onset u N ≤ limit := by
  let N := slopeCutoff u p
  have hn : 1 ≤ N := Nat.pow_pos (by decide)
  have ht : onset u N ≤ 3^3000*N := by
    unfold onset
    split
    · exact Phase14.Tail.tailStart_le N hn
    exact Rays.tailStart_le N hn
  have low : N ≤ 3^3000*N := Nat.le_mul_of_pos_left N (Nat.pow_pos (by decide))
  have eq : 3^(shellCost u*(10*p+1)+3007) = 2187*(3^3000*N) := by
    rw [Nat.add_comm,show 3007 = 7+3000 by decide,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    rfl
  change Stars.horizon u N ≤ _ ∧ 1440*onset u N ≤ _
  rw [eq]
  unfold Stars.horizon
  split <;> omega

end IMark.Long.OutcomeLoss
