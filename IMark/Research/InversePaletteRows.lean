import IMark.Research.InversePaletteClass
import IMark.Research.InverseQuietShift

/-!
# Nonzero colours and the two possible traces

The colour at the origin determines the lattice of residues. Each aligned
profile has the same two traces as a translated standard profile. For the
converse, complete a trace by the finitely many omitted offsets and apply
the classification of the standard input.
-/

namespace IMark.Long.Inverse.Quiet.Palette

open Rank

variable {u v r t : Nat} {R S : Colour} {X : Plane} {i j : Int}

/-- Three is the inverse of two modulo five, whose multiplicative order is four. -/
def shade (r : Nat) : Colour := fun i j => 2^((i-j)%4).toNat*r%5

private theorem scale (r : Nat) (z : Int) :
    2^(z%4).toNat*r%5 = (if z%4 = 0 then r%5 else if z%4 = 1 then
      2*r%5 else if z%4 = 2 then 4*r%5 else 8*r%5) := by
  have cases : z%4 = 0 ∨ z%4 = 1 ∨ z%4 = 2 ∨ z%4 = 3 := by omega
  rcases cases with e|e|e|e <;> simp [e]

theorem phase (r : Nat) (pos : 1 ≤ r) (lt : r ≤ 4) : Phase (shade r) := by
  constructor <;> intro i j <;> simp only [shade, scale]
  all_goals repeat' split
  all_goals omega

theorem spread (P : Int → Prop) (adj : ∀ k, P k ↔ P (k-1)) (base : P 0) (j : Int) :
    P j := by
  suffices aux : ∀ n : Nat, ∀ k : Int, k.natAbs ≤ n → P k from aux j.natAbs j (by omega)
  intro n
  induction n with
  | zero =>
    intro k e
    rw [show k = 0 by omega]
    exact base
  | succ n ih =>
    intro k e
    by_cases d : 0 < k
    · exact (adj k).mpr (ih _ (by omega))
    by_cases r : k = 0
    · rwa [r]
    have q := (adj (k+1)).mp (ih _ (by omega))
    rwa [show k+1-1=k by omega] at q

theorem agree (p : Phase R) (q : Phase S) (e : R 0 0 = S 0 0) : R = S := by
  funext i j
  have col : R 0 j = S 0 j := by
    apply spread (P := fun k => R 0 k = S 0 k) _ e
    intro k
    rw [p.third,q.third]
    have a := p.range 0 k
    have b := q.range 0 k
    omega
  apply spread (P := fun k => R k j = S k j) _ col
  intro k
  rw [p.half,q.half]
  have a := p.range k j
  have b := q.range k j
  omega

theorem determine (p : Phase R) : R = shade (R 0 0) := by
  obtain ⟨a,b⟩ := p.range 0 0
  apply agree p (phase _ a b)
  change R 0 0 = 1*R 0 0%5
  omega

private theorem flat_law (g : Star u v) : Law u v (standardGrid u) :=
  fun _ _ t => ordinary_rule g t

/-- Continue any trace of the translated input towards offset zero,
obtaining a trace of the untranslated input. -/
private def fill (u v d : Nat) (x : Nat → Bool) (n : Nat) : Bool :=
  if 0 < u ∧ 0 < v ∧ n < d then
    !(signal u n || fill u v d x (n+u) || fill u v d x (n+v))
  else x (n-d)
termination_by d-n
decreasing_by all_goals omega

private theorem filled (g : Star u v) (p : Phase R) {x : Nat → Bool}
    (a : Row u v (grid u R) i j x) :
    Row u v (standardGrid u) i j (fill u v (delta (R i j)) x) := by
  let d := delta (R i j)
  have := g.pos
  intro n
  change Rule u v (signal u) (fill u v d x) n
  unfold Rule
  by_cases hn : n < d
  · rw [fill,ite_eq_left (by omega)]
  rw [fill,ite_eq_right (by omega),fill,ite_eq_right (by omega),fill,ite_eq_right (by omega)]
  have play := a (n-d)
  unfold Rule at play
  rw [inputs p,show n-d+delta (R i j) = n by unfold d at *; omega,
    show n-d+u=n+u-d by omega,show n-d+v=n+v-d by omega] at play
  exact play

def otherRow (u : Nat) (R : Colour) (i j : Int) (n : Nat) :=
  rival u (standardGrid u) i j (n+delta (R i j))

theorem alternate (g : Star u v) (p : Phase R) (i j : Int) :
    Row u v (grid u R) i j (otherRow u R i j) := by
  intro n
  unfold Rule otherRow
  rw [inputs p,show n+u+delta (R i j)=n+delta (R i j)+u by omega,
    show n+v+delta (R i j)=n+delta (R i j)+v by omega]
  exact play g (flat_law g) (five_standard g) i j _

theorem different (g : Star u v) (p : Phase R) (i j : Int) :
    otherRow u R i j ≠ grid u R i j := by
  intro eq
  have e := (congrFun eq (R i j)).trans ((full g p).2 i j)
  obtain ⟨lo,hi⟩ := p.range i j
  have cases : R i j = 1 ∨ R i j = 2 ∨ R i j = 3 ∨ R i j = 4 := by omega
  unfold otherRow at e
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases cases with b|b|b|b <;> rw [b] at e <;> change true = false at e <;> contradiction

theorem exact (g : Star u v) (p : Phase R) {x : Nat → Bool} :
    Row u v (grid u R) i j x ↔ x = grid u R i j ∨ x = otherRow u R i j := by
  constructor
  · intro a
    have options := choices g (flat_law g) (five_standard g) (filled g p a)
    rcases options with e|e
    · left
      funext t
      have q := congrFun e (t+delta (R i j))
      rw [fill,ite_eq_right (by omega),Nat.add_sub_cancel] at q
      exact q
    right
    funext t
    have q := congrFun e (t+delta (R i j))
    rw [fill,ite_eq_right (by omega),Nat.add_sub_cancel] at q
    exact q
  rintro (rfl|rfl)
  · exact (full g p).1 i j
  exact alternate g p i j

theorem twin (g : Star u v) (p : Phase R) : Two u v (grid u R) :=
  ⟨_,alternate g p 0 0,different g p 0 0,fun _ a => (exact g p).mp a⟩

theorem no_bound (g : Star u v) (p : Phase R) (a : Real u v X) (w : Avoid R X) :
    ¬∃ c, PaperBound u v c := by
  have e := classify g p (a.law g) w
  rw [e] at a
  exact (two_iff g).mpr ⟨_,a,twin g p⟩

end IMark.Long.Inverse.Quiet.Palette
