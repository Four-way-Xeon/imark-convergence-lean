import IMark.Research.PulseMergeAssemble
import IMark.Research.Transfer14Check

/-!
# A smaller resolution format for the long six-win proof

Use small bit indices for the local affine variables. The indexing
formula is only a proposed compression. If decoding does not recover
the original point, the checker substitutes an always-true clause.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

namespace Packed
open Rank.Transfer.Check
variable (s : Case) {k : Nat} {f : Nat → Nat}

def slot (s : Case) (p : Point) : Nat :=
  if p.a = 0 then
    1+256*(p.b/10000)+(p.b%10000+72-s.base)
  else
    1+256*(2+p.a%29)+(p.b+72-s.base*p.a/s.slope)

def decode (s : Case) (x : Nat) : Point :=
  let j := (x-1)/256
  let b := (x-1)%256
  if j<2 then ⟨0,j*10000+s.base+b-72⟩
  else
    let a := (0x1b00361800006c00001200000048d80c000009082406000403020100 >>> (8*(j-2)))%256
    ⟨a,s.base*a/s.slope+b-72⟩

def letter (s : Case) (l : Literal) : Nat :=
  let i := slot s l.p
  if decode s i == l.p then
    if l.positive then pos i else neg i
  else top

def union (s : Case) : ResidueHits.Clause → Nat
  | [] => 0
  | l::ls => letter s l ||| union s ls

/-- The arithmetic on the instruction is used solely to select a
previously proved input clause. Out-of-range indices give a tautology. -/
def key (r : Nat) := 8*((r/8/2048)*10000000+r/8%2048)+r%8

def mapClause (s : Case) : Option ResidueHits.Clause → Nat
  | none => top
  | some c => union s c

def input (s : Case) (r : Nat) : Nat := mapClause s (s.input (key r))

noncomputable def env (s : Case) (k : Nat) (f : Nat → Nat) : Env := by
  classical
  exact fun i => decide (s.atom k f (decode s i))

private theorem single {l : Literal} (g : s.eval k f l) : Holds (env s k f) (letter s l) := by
  classical
  unfold letter
  dsimp only
  split
  · rename_i h
    have eq := beq_iff_eq.mp h
    unfold Case.eval at g
    split
    · rename_i p
      exact holds_pos.mpr (by simp only [env,decide_eq_true_eq,eq];rw [ite_eq_left p] at g;exact g)
    rename_i p
    exact holds_neg.mpr (by simp only [env,decide_eq_false_iff_not,eq];rw [ite_eq_right p] at g;exact g)
  exact holds_top

private theorem packed (c : ResidueHits.Clause) (g : UnitProof.Holds (s.eval k f) c) :
    Holds (env s k f) (union s c) := by
  induction c with
  | nil => obtain ⟨l,m,_⟩ := g;contradiction
  | cons a c ih =>
    rw [union,holds_union]
    obtain ⟨l,m,h⟩ := g
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl (single s h)
    exact .inr (ih ⟨l,m,h⟩)

private theorem valid_input (x : Option ResidueHits.Clause)
    (hx : ∀ c, x = some c → UnitProof.Holds (s.eval k f) c) :
    Holds (env s k f) (mapClause s x) := by
  cases x with
  | none => exact holds_top
  | some c => exact packed s c (hx c rfl)

theorem pass (v : s.Valid) (q : ∀ g : Env, (∀ i, Holds g (input s i)) → False) : s.Pass := by
  apply s.apply_inputs v
  intro k f all
  exact q (env s k f) (fun i => valid_input s (s.input (key i)) (all (key i)))

end Packed

end IMark.Long.Pulse.Sixth.Merge
