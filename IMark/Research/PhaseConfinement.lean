import IMark.Research.PhaseConfinementData
import IMark.Research.ResidueBounds
import IMark.Research.FiveTest
import IMark.Research.RankLiftWalk

/-!
# Three consecutive heights characterize failure of pointwise convergence

Lift the phase of the latest pair of true zeros to an integer by taking
balanced increments modulo five. In the first game the endpoints are
two heaps apart, in the second they are adjacent. An eventual restriction
to any three consecutive heights excludes two endpoint residues. The
checked local implications turn these exclusions into an eventual
absence of losing multiples of five.

Conversely, without such multiples the possible endpoint residues
already have representatives in an interval of length two. Differences
of those representatives telescope exactly, with no hypothesis on gaps
between successive pairs.
-/

namespace IMark.Long.PhaseConfinement

open Rank Phase

/-- Confinement on a tail to three consecutive integer heights. -/
def Narrow (X : Nat → Int) : Prop :=
  ∃ N : Nat, ∃ c : Int, ∀ n : Nat, N ≤ n → c ≤ X n ∧ X n ≤ c+2

/-- Every tail includes two heights at distance at least three. -/
def Spread (X : Nat → Int) : Prop :=
  ∀ N : Nat, ∃ m n : Nat, N ≤ m ∧ N ≤ n ∧ X m+3 ≤ X n

abbrev X14 := walk Phase14.Pair 2 (-2)
abbrev X23 := walk Lift.Pair 1 2

variable {u v r : Nat} {X : Nat → Int}

theorem spread_iff : Spread X ↔ ¬ Narrow X := by
  constructor
  · rintro wide ⟨N,c,f⟩
    obtain ⟨m,n,hm,hn,sep⟩ := wide N
    have := f m hm
    have := f n hn
    omega
  · intro notNarrow N
    apply Classical.byContradiction
    intro small
    have close (m n : Nat) (hm : N ≤ m) (hn : N ≤ n) : X n ≤ X m+2 :=
      Int.le_of_not_gt fun e => small ⟨m,n,hm,hn,by omega⟩
    apply notNarrow
    by_cases low : ∃ m, N ≤ m ∧ X m+2 ≤ X N
    · obtain ⟨m,hm,em⟩ := low
      exact ⟨N,X N-2,fun n hn => by
        have := close n N hn (by omega)
        have := close m n hm hn
        omega⟩
    by_cases mid : ∃ m, N ≤ m ∧ X m < X N
    · obtain ⟨m,hm,em⟩ := mid
      exact ⟨N,X N-1,fun n hn => by
        have h : ¬X n+2 ≤ X N := fun e => low ⟨n,hn,e⟩
        have := close m n hm hn
        omega⟩
    exact ⟨N,X N,fun n hn => ⟨Int.le_of_not_gt fun e => mid ⟨n,hn,e⟩,
      close N n (by omega) hn⟩⟩

theorem Missing.avoid (h : Missing u v r) (hr : r < 5) : Avoid u v r := by
  obtain ⟨B,f⟩ := h
  refine ⟨B+3,?_⟩
  intro x hx hq hz
  rcases hq with hq|hq
  · exact False.elim (f _ (by omega) hq hz)
  exact f _ (by omega) (by omega)

/-- Every residue seen infinitely often is also seen infinitely
often as one member of a marked pair. -/
theorem avoid_iff_missing (g : Star u v) (hr : r < 5) : Avoid u v r ↔ Missing u v r := by
  refine ⟨?_,fun h => h.avoid hr⟩
  have e : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases e with rfl|rfl|rfl|rfl|rfl
    · exact pairs10
    · exact pairs11
    · exact pairs12
    · exact pairs13
    · exact pairs14
  · rcases e with rfl|rfl|rfl|rfl|rfl
    · exact pairs20
    · exact pairs21
    · exact pairs22
    · exact pairs23
    · exact pairs24

/-- An eventually missing residue must force the central residue to
be eventually missing too. The two ordinary residues always return. -/
theorem Missing.center (h : Missing u v r) (g : Star u v) (hr : r < 5) : Missing u v 0 := by
  have e : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases e with rfl|rfl|rfl|rfl|rfl
    · exact h
    · obtain ⟨N,f⟩ := h
      obtain ⟨m,hm,_,hr,hz⟩ := ResidueHits.window14_one N
      exact False.elim (f m hm hr hz)
    · exact single12 h
    · exact single13 h
    · obtain ⟨N,f⟩ := h
      obtain ⟨m,hm,_,hr,hz⟩ := ResidueHits.window14_four N
      exact False.elim (f m hm hr hz)
  · rcases e with rfl|rfl|rfl|rfl|rfl
    · exact h
    · exact single21 h
    · obtain ⟨N,f⟩ := h
      obtain ⟨m,hm,_,hr,hz⟩ := ResidueHits.window23_two N
      exact False.elim (f m hm hr hz)
    · obtain ⟨N,f⟩ := h
      obtain ⟨m,hm,_,hr,hz⟩ := ResidueHits.window23_three N
      exact False.elim (f m hm hr hz)
    · exact single24 h

theorem missing_iff (g : Star u v) : Missing u v 0 ↔ ¬ Pointwise u v := by
  rw [Stars.pointwise_iff_five g]
  constructor
  · rintro ⟨N,f⟩ hit
    obtain ⟨m,hm,hd,z⟩ := hit N
    exact f m hm (Nat.mod_eq_zero_of_dvd hd) z
  · intro miss
    obtain ⟨N,hN⟩ := Classical.not_forall.mp miss
    exact ⟨N,fun x hx e z => hN ⟨x,hx,Nat.dvd_of_mod_eq_zero e,z⟩⟩

/-- In either starred game, the single central test may equivalently
be replaced by simultaneous recurrence on all five residue classes. -/
theorem pointwise_iff_all_residues (g : Star u v) :
    Pointwise u v ↔ ∀ r : Nat, r < 5 → ∀ N : Nat,
      ∃ x, N ≤ x ∧ x%5 = r ∧ value u v x = 0 := by
  constructor
  · intro hp r hr N
    apply Classical.byContradiction
    intro no
    have miss : Missing u v r := ⟨N,fun x hx e z => no ⟨x,hx,e,z⟩⟩
    exact (missing_iff g).mp (miss.center g hr) hp
  · intro all
    apply (Stars.pointwise_iff_five g).mpr
    intro N
    obtain ⟨x,hx,e,z⟩ := all 0 (by decide) N
    exact ⟨x,hx,Nat.dvd_of_mod_eq_zero e,z⟩

/-- One member of the pair has the requested residue. The distance
between the members is two for the first game and one for the second. -/
theorem pointwise_iff_all_pairs (g : Star u v) :
    Pointwise u v ↔ ∀ r : Nat, r < 5 → ∀ N : Nat, ∃ x, N ≤ x ∧
      (x%5 = r ∨ x%5 = (r+(3-u))%5) ∧
      value u v x = 0 ∧ value u v (x-(3-u)) = 0 := by
  constructor
  · intro hp r hr N
    apply Classical.byContradiction
    intro no
    have skip : Avoid u v r := ⟨N,fun x hx e z w => no ⟨x,hx,e,z,w⟩⟩
    have miss := (avoid_iff_missing g hr).mp skip
    exact (missing_iff g).mp (miss.center g hr) hp
  · intro all
    apply Classical.byContradiction
    intro bad
    obtain ⟨N,skip⟩ := ((missing_iff g).mpr bad).avoid (by decide)
    obtain ⟨x,hx,e,z,w⟩ := all 0 (by decide) N
    exact skip x hx e z w

private theorem telescope {P : Nat → Prop} [DecidablePred P] {mul bias lo : Int} {B : Nat}
    (bands : ∀ n : Nat, B ≤ n → P n →
      lo ≤ mul*(n : Int)%5 ∧ mul*(n : Int)%5 ≤ lo+2) :
    Narrow (walk P mul bias) := by
  by_cases hit : ∃ t : Nat, B ≤ t ∧ P t
  · obtain ⟨t,ht,pt⟩ := hit
    let C := walk P mul bias t - (mul*(t : Int))%5
    have lift (n : Nat) (hn : t ≤ n) :
        walk P mul bias n = C + (mul*(last P n : Int))%5 ∧
        lo ≤ (mul*(last P n : Int))%5 ∧ (mul*(last P n : Int))%5 ≤ lo+2 := by
      induction n with
      | zero =>
        have eq := show 0 = t by omega
        rw [eq,last_pair pt]
        exact ⟨by unfold C; omega,bands t ht pt⟩
      | succ n ih =>
        by_cases e : n+1 = t
        · rw [e,last_pair pt]
          exact ⟨by unfold C; omega,bands t ht pt⟩
        obtain ⟨h,hl,hr⟩ := ih (by omega)
        by_cases p : P (n+1)
        · have b := bands (n+1) (by omega) p
          rw [last_pair p,walk,ite_eq_left p,Int.mul_sub,Lift.bal]
          exact ⟨by omega,b⟩
        rw [last,walk,ite_eq_right p,ite_eq_right p,Int.add_zero]
        exact ⟨h,hl,hr⟩
    refine ⟨t,C+lo,?_⟩
    intro n hn
    obtain ⟨_,_,_⟩ := lift n hn
    omega
  · have flat (n : Nat) (hn : B ≤ n) : walk P mul bias n = walk P mul bias B := by
      induction n with
      | zero => rw [show B = 0 by omega]
      | succ n ih =>
        by_cases e : B = n+1
        · rw [e]
        rw [walk,ite_eq_right (show ¬P (n+1) from fun h => hit ⟨_,hn,h⟩),Int.add_zero]
        exact ih (by omega)
    exact ⟨B,walk P mul bias B,fun n hn => by rw [flat n hn]; omega⟩

theorem narrow14_iff : Narrow X14 ↔ Missing 1 4 0 := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  constructor
  · rintro ⟨B,c,bound⟩
    let k := ((3*(c+1))%5).toNat
    have hk : k < 5 := by unfold k; omega
    apply Missing.center (r := k) _ g hk
    apply (avoid_iff_missing g hk).mp
    refine ⟨B,?_⟩
    intro x hx r z w
    have pair : Phase14.Pair x := by simp [Phase14.Pair,Phase14.zeroAt,Lift.zeroAt,z,w]
    have eq := congruent (P := Phase14.Pair) (mul := 2) (bias := -2) x
    rw [last_pair pair] at eq
    have h := bound x hx
    unfold X14 at h
    unfold k at r
    omega
  · rintro ⟨B,none⟩
    apply telescope (B := B+2) (lo := 1)
    intro n hn p
    simp only [Phase14.Pair,Phase14.zeroAt,Lift.zeroAt,decide_eq_true_eq] at p
    have no (x : Nat) (hx : B ≤ x) (h : value 1 4 x = 0) : x%5 ≠ 0 :=
      fun e => none x hx e h
    have := no n (by omega) p.1
    have := no (n-2) (by omega) p.2
    omega

theorem narrow23_iff : Narrow X23 ↔ Missing 2 3 0 := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  constructor
  · rintro ⟨B,c,bound⟩
    let k := ((c+1)%5).toNat
    have hk : k < 5 := by unfold k; omega
    apply Missing.center (r := k) _ g hk
    apply (avoid_iff_missing g hk).mp
    refine ⟨B,?_⟩
    intro x hx r z w
    have pair : Lift.Pair x := by simp [Lift.Pair,Lift.zeroAt,z,w]
    have eq := congruent (P := Lift.Pair) (mul := 1) (bias := 2) x
    rw [last_pair pair] at eq
    have h := bound x hx
    unfold X23 at h
    unfold k at r
    omega
  · rintro ⟨B,none⟩
    apply telescope (B := B+1) (lo := 2)
    intro n hn p
    simp only [Lift.Pair,Lift.zeroAt,decide_eq_true_eq] at p
    have no (x : Nat) (hx : B ≤ x) (h : value 2 3 x = 0) : x%5 ≠ 0 :=
      fun e => none x hx e h
    have := no n (by omega) p.1
    have := no (n-1) (by omega) p.2
    omega

theorem failure_iff14 : ¬ Pointwise 1 4 ↔ Narrow X14 :=
  ((narrow14_iff).trans (missing_iff (.inl ⟨rfl,rfl⟩))).symm

theorem failure_iff23 : ¬ Pointwise 2 3 ↔ Narrow X23 :=
  ((narrow23_iff).trans (missing_iff (.inr ⟨rfl,rfl⟩))).symm

theorem pointwise_iff14 : Pointwise 1 4 ↔ Spread X14 := by
  rw [spread_iff,← failure_iff14,Classical.not_not]

theorem pointwise_iff23 : Pointwise 2 3 ↔ Spread X23 := by
  rw [spread_iff,← failure_iff23,Classical.not_not]

end IMark.Long.PhaseConfinement
