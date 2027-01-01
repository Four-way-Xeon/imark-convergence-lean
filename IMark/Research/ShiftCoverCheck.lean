import IMark.Research.LaneCheck

/-!
# Local implications for exact shifted multiples

The certificate uses affine points a*k+b, with the common base
x=k+1. A tested heap is exactly 2^i*3^j*x+t-loss. Its positivity
is checked before natural subtraction. A zero source disables the
source assumption entirely.
-/

namespace IMark.Long.ShiftCover

structure Spec where
  u : Nat
  v : Nat
  source : Nat
  cap : Nat
  loss : Nat
  shifts : List Nat

def Marked (s : Spec) (n : Nat) : Prop :=
  ∃ t ∈ s.shifts, s.loss < n+t ∧ value s.u s.v (n+t-s.loss) = 0

instance (s : Spec) : DecidablePred (Marked s) := fun n => by unfold Marked; infer_instance

def Lift (s : Spec) : Prop :=
  ∀ x, 0 < x → (0 < s.source → value s.u s.v (s.source*x) = 0) →
    ∃ i j : Nat, 2^i*3^j ≤ s.cap ∧ Marked s (2^i*3^j*x)

namespace Check

open ResidueHits

def game (s : Spec) : LaneGrid.Check.Spec := ⟨s.u,s.v,0,0,0⟩

private def test (s : Spec) (i j t : Nat) : Option Clause :=
  let d := 2^i*3^j
  if t ∈ s.shifts ∧ s.loss < d+t ∧ d ≤ s.cap then
    some [⟨⟨d,d+t-s.loss⟩,false⟩]
  else none

def input (s : Spec) (n : Nat) : Option Clause :=
  if n%8 = 1 then test s (n/8%32) (n/256%32) (n/8192)
  else if n%8 = 7 then
    if 0 < s.source then some [⟨⟨s.source,s.source⟩,true⟩] else none
  else LaneGrid.Check.standard (game s) (point (n/8)) (n%8)

def check (s : Spec) (data : List Step) := UnitProof.check (input s) data

theorem initial {s : Spec} (g : Rank.Star s.u s.v) {x : Nat} (hx : 0 < x)
    (hz : 0 < s.source → value s.u s.v (s.source*x) = 0)
    (miss : ¬ ∃ i j : Nat, 2^i*3^j ≤ s.cap ∧ Marked s (2^i*3^j*x)) :
    ∀ n c, input s n = some c →
      UnitProof.Holds (LaneGrid.Check.truth (game s) (x-1)) c := by
  let k := x-1
  have eq (d : Nat) : d*x = d*k+d := by
    rw [← Nat.mul_succ,show k.succ = x by unfold k; omega]
  have tested (i j t : Nat) (c : Clause) (h : test s i j t = some c) :
      UnitProof.Holds (LaneGrid.Check.truth (game s) k) c := by
    let d := 2^i*3^j
    simp only [test] at h
    split at h <;> try contradiction
    rename_i hh
    cases h
    obtain ⟨ht,lo,up⟩ : t ∈ s.shifts ∧ s.loss < d+t ∧ d ≤ s.cap := hh
    refine ⟨⟨⟨d,d+t-s.loss⟩,false⟩,List.mem_singleton_self _,?_⟩
    change value s.u s.v (d*k+(d+t-s.loss)) ≠ 0
    intro z
    apply miss
    refine ⟨i,j,up,t,ht,?_,?_⟩
    · change s.loss < d*x+t
      rw [eq]; omega
    change value s.u s.v (d*x+t-s.loss) = 0
    rwa [eq,show d*k+d+t-s.loss = d*k+(d+t-s.loss) by omega]
  intro n c he
  unfold input at he
  split at he
  · exact tested _ _ _ _ he
  split at he
  · split at he <;> try contradiction
    rename_i hs
    cases he
    refine ⟨⟨⟨s.source,s.source⟩,true⟩,List.mem_singleton_self _,?_⟩
    change value s.u s.v (s.source*k+s.source) = 0
    rw [← eq]
    exact hz hs
  exact LaneGrid.Check.standard_sound (s := game s) g he

theorem sound {s : Spec} (g : Rank.Star s.u s.v) {data : List Step}
    (ok : check s data = true) : Lift s := by
  intro x hx hz
  apply Classical.byContradiction
  intro miss
  exact UnitProof.sound (initial g hx hz miss) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end Check
end IMark.Long.ShiftCover
