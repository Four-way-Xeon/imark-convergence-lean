import IMark.Research.RayInterlace14

/-!
# Matching interlaced marks to losing centres

If neither of the first two candidates in the four-centre theorem loses,
the next pair exists and the outcome on an associated ternary ray flips.
Two applications give a matching with multiplicity at most two. A
single centre can identify two sources only on adjacent ternary levels.
-/

namespace IMark.Long.FirstEvent14.Interlace

open Drift (Z)

variable {x y c : Nat}

/-- A centre recovers the possible source scale by its residue modulo
three. Only the two adjacent scales 3 and 9 remain to distinguish. -/
def decode (c : Nat) : Nat :=
  if c%3=0 then c/2 else if c%3=1 then c+5 else 2*c+5

def Matches (x c : Nat) : Prop :=
  5 ∣ c ∧ Z c ∧ (decode c = 3*(x+2) ∨ decode c = 9*(x+2))

private theorem direct (p : Pair x) (h : ¬ clear x ∨ Z (6*x+12)) :
    ∃ c, 5 ∣ c ∧ Z c ∧ decode c = 3*(x+2) := by
  have r := p.1.1
  rcases h with h|h
  · by_cases a : Z ((3*x+1)/2)
    · exact ⟨_,by omega,a,by unfold decode; split <;> first | omega | split <;> omega⟩
    have b : Z (3*x+1) := Classical.byContradiction fun w => h ⟨a,w⟩
    exact ⟨_,by omega,b,by unfold decode; split <;> first | omega | split <;> omega⟩
  · exact ⟨_,by omega,h,by unfold decode; split <;> omega⟩

theorem match_exists (p : Pair x) : ∃ c, Matches x c := by
  by_cases h : ¬ clear x ∨ Z (6*x+12)
  · obtain ⟨c,d,z,e⟩ := direct p h
    exact ⟨c,d,z,.inl e⟩
  have q := (advance p (Classical.byContradiction fun u => h (.inl u))).1
  have v : ¬ clear (3*x+4) ∨ Z (6*(3*x+4)+12) := by
    by_cases u : clear (3*x+4)
    · right
      apply (advance q u).2.mpr
      rw [show 2*(3*x+4)+4=6*x+12 by omega]
      exact fun t => h (.inr t)
    · exact .inl u
  obtain ⟨c,d,z,e⟩ := direct q v
  exact ⟨c,d,z,.inr (by omega)⟩

theorem Matches.bounds (h : Matches x c) : 3*x+1 ≤ 2*c ∧ c ≤ 18*(x+2) := by
  have q := h.2.2
  unfold decode at q
  split at q
  · have d := h.1
    omega
  · split at q <;> omega

theorem Matches.adjacent (p : Matches x c) (q : Matches y c) :
    x = y ∨ x = 3*y+4 ∨ y = 3*x+4 := by
  have a := p.2.2
  have b := q.2.2
  omega

/-- Any three pairs using the same centre include two identical pairs. -/
theorem Matches.two {z : Nat} (p : Matches x c) (q : Matches y c) (r : Matches z c) :
    x=y ∨ x=z ∨ y=z := by
  have a := p.2.2
  have b := q.2.2
  have e := r.2.2
  omega

/-- The six options are the first, second and fourth candidates at the
current level and their counterparts at the next ternary level. -/
theorem Matches.options (h : Matches x c) :
    2*c=3*x+1 ∨ c=3*x+1 ∨ c=6*x+12 ∨ 2*c=9*x+13 ∨ c=9*x+13 ∨ c=18*x+36 := by
  have q := h.2.2
  unfold decode at q
  split at q
  · omega
  · split at q <;> omega

def Band (n x : Nat) := Pair x ∧ n ≤ x+2 ∧ x+2 < 3*n

/-- The same assignment works for every factor-three band. -/
noncomputable def assign (p : {x // Pair x}) : Nat :=
  Classical.choose (match_exists p.property)

theorem assigned (p : {x // Pair x}) : Matches p.val (assign p) :=
  Classical.choose_spec (match_exists p.property)

theorem band (n : Nat) :
    Function.Injective (fun x : {x // Band n x} => assign ⟨x.val,x.property.1⟩) := by
  intro a b e
  have p := assigned ⟨a.val,a.property.1⟩
  have q := assigned ⟨b.val,b.property.1⟩
  change assign ⟨a.val,a.property.1⟩ = assign ⟨b.val,b.property.1⟩ at e
  rw [e] at p
  have r : a.val = b.val ∨ a.val = 3*b.val+4 ∨ b.val = 3*a.val+4 := p.adjacent q
  obtain ⟨l,u⟩ := a.property.2
  obtain ⟨v,w⟩ := b.property.2
  exact Subtype.ext (by omega)

def Primitive (x : Nat) := Pair x ∧ ¬ 3 ∣ x+2

theorem primitive :
    Function.Injective (fun x : {x // Primitive x} => assign ⟨x.val,x.property.1⟩) := by
  intro a b e
  have p := assigned ⟨a.val,a.property.1⟩
  have q := assigned ⟨b.val,b.property.1⟩
  change assign ⟨a.val,a.property.1⟩ = assign ⟨b.val,b.property.1⟩ at e
  rw [e] at p
  have r : a.val = b.val ∨ a.val = 3*b.val+4 ∨ b.val = 3*a.val+4 := p.adjacent q
  have l := a.property.2
  have u := b.property.2
  exact Subtype.ext (by omega)

end IMark.Long.FirstEvent14.Interlace
