import IMark.Research.PulseRuns

/-!
# Checking implications between finite outcome patterns

Every point represents the heap a*k+b with an arbitrary k. A problem
contains a list of source literals and a list that must follow. The
extra clause says at least one required literal is wrong.
-/

namespace IMark.Long.Pulse.Sixth.Seven

open ResidueHits Sparse

def game : LaneGrid.Check.Spec := ⟨2,3,0,0,0⟩

abbrev valAt (k : Nat) := LaneGrid.Check.truth game k

def Matches (k : Nat) (xs : Clause) := ∀ l ∈ xs, valAt k l

def Entails (src dst : Clause) := ∀ k, Matches k src → Matches k dst

def input (src dst : Clause) (r : Nat) : Option Clause :=
  if r%8=1 then (src[r/8]?).map fun l => [l]
  else if r%8=7 then some (dst.map Literal.flip)
  else LaneGrid.Check.standard game (point (r/8)) (r%8)

variable {k r : Nat} {src dst c : Clause} {data : List Step}

private theorem flip (l : Literal) : valAt k l.flip ↔ ¬ valAt k l := by
  unfold valAt LaneGrid.Check.truth Literal.flip
  cases h : l.positive <;> simp

private theorem initial (inSrc : Matches k src) (bad : ¬ Matches k dst)
    (he : input src dst r = some c) : UnitProof.Holds (valAt k) c := by
  unfold input at he
  split at he
  · cases e : src[r/8]? with
    | none => simp [e] at he
    | some l =>
      rw [e] at he
      cases he
      exact ⟨l,List.mem_singleton_self _,inSrc _ (List.mem_of_getElem? e)⟩
  split at he
  · cases he
    have h : ∃ l ∈ dst, ¬ valAt k l := by
      apply Classical.byContradiction
      exact fun no => bad (fun l m => Classical.byContradiction (fun h => no ⟨l,m,h⟩))
    obtain ⟨l,m,h⟩ := h
    exact ⟨_,List.mem_map.mpr ⟨l,m,rfl⟩,(flip _).mpr h⟩
  exact LaneGrid.Check.standard_sound (s := game) (by right;exact ⟨rfl,rfl⟩) he

theorem sound (ok : UnitProof.check (input src dst) data = true) : Entails src dst := by
  intro t m
  apply Classical.byContradiction
  intro bad
  exact UnitProof.sound (fun _ _ he => initial m bad he)
    (fun l h nh => (flip l).mp nh h) ok

/-- The first heap of the sampled run is 2592*k+2045. -/
def seven : Clause :=
  (List.range 7).map fun i => ⟨⟨2592,2045+6*i⟩,true⟩

def band (a b w x : Nat) : Clause :=
  (List.range w).map fun i => ⟨⟨a,b+i⟩,x.testBit i⟩

def half : Nat := 0x4630c318c3106
def third : Nat := 0x88863186

def words : Clause := band 1296 993 51 half ++ band 864 662 34 third

/-- The third-quotient word supplies the first two probes. -/
def probes : Clause := [⟨⟨864,680⟩,true⟩,⟨⟨864,693⟩,true⟩,
  ⟨⟨1296,1012⟩,true⟩,⟨⟨1296,1034⟩,true⟩]

end IMark.Long.Pulse.Sixth.Seven
