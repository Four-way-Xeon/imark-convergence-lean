import IMark.Research.LaneGrid

/-!
# Local certificates for the four-row square

The parameters x,y,z are the projected offsets on rows 2,3,6 from
the complete progression r on row 1. Each table either rules out this
configuration directly or excludes the division gates on one other
progression in row 2 or row 6. The latter tables have thirty slots
covering all possible divisions over one block.
-/

namespace IMark.Long.FourLane

open LaneGrid LaneGrid.Check ResidueHits

variable {s : Check.Spec} {A B r i k d q : Nat} {c : Clause} {p : Point}

/-- A positive mode identifies the row with a competing free progression. -/
def mode (s : Check.Spec) :=
  if s.u = 1 ∧ s.x = 4 ∧ s.y = 1 ∧ s.z = 0 then 2
  else if ((s.x = 2*s.u ∧ s.y = 5-2*s.u) ∨ (s.y = 2*s.u ∧ s.x = 5-2*s.u)) ∧
      (s.z = s.u ∨ s.z = 5-s.u) then 6
  else 0

def slope (s : Check.Spec) :=
  if mode s = 2 then 72 else if mode s = 6 then 216 else 648

/-- The fixed starting offsets have top coordinates 1456 and 1446
on row 2, or 1440 for both divisors on row 6. -/
def spot (s : Check.Spec) (i : Nat) : Point :=
  if i < 18 then ⟨18,(if mode s = 2 then 364 else 120)+5*i⟩
  else ⟨12,(if mode s = 2 then 241 else 80)+5*(i-18)⟩

structure Frame (s : Check.Spec) (A B r : Nat) : Prop where
  top : Bands.Full s.u s.v 1 A B r
  half : Bands.Full s.u s.v 2 A B (r+s.x)
  third : Bands.Full s.u s.v 3 A B (r+s.y)
  sixth : Bands.Full s.u s.v 6 A B (r+s.z)

private def onRow (s : Check.Spec) (d q : Nat) (p : Point) : Prop :=
  d*p.a = slope s ∧ d*p.b ≤ 4095 ∧ (d*p.b)%5 = q

private instance (s : Check.Spec) (d q : Nat) (p : Point) : Decidable (onRow s d q p) :=
  by unfold onRow; infer_instance

private def given (s : Check.Spec) (p : Point) : Prop :=
  onRow s 1 0 p ∨ onRow s 2 s.x p ∨ onRow s 3 s.y p ∨ onRow s 6 s.z p

private instance (s : Check.Spec) (p : Point) : Decidable (given s p) :=
  by unfold given; infer_instance

private def input (s : Check.Spec) (i ref : Nat) : Option Clause :=
  let p : Point := ⟨ref/8/4096,ref/8%4096⟩
  if ref%8 = 1 then
    if given s p then some [⟨p,true⟩] else none
  else if ref%8 = 7 then
    if mode s ≠ 0 then some [⟨spot s i,true⟩] else none
  else Check.standard s p (ref%8)

def test (s : Check.Spec) (i : Nat) := UnitProof.check (input s i)

structure Aligned (s : Check.Spec) (A B r k : Nat) : Prop where
  lo : A ≤ slope s*k
  hi : slope s*k + 4095 ≤ B
  eq : (slope s*k)%5 = r%5

private theorem ground (ha : Aligned s A B r k) (hd : 0 < d)
    (full : Bands.Full s.u s.v d A B (r+q)) (h : onRow s d q p) :
    value s.u s.v (p.atIndex k) = 0 := by
  obtain ⟨e,w,res⟩ := h
  have eq : d*p.atIndex k = slope s*k + d*p.b := by
    unfold Point.atIndex
    rw [Nat.mul_add,← Nat.mul_assoc,e]
  have hx : (d*p.atIndex k)%5 = (r+q)%5 := by
    rw [eq,Nat.add_mod,ha.eq,res]
    omega
  have t := full _ (by rw [eq]; have := ha.lo; omega)
    (by rw [eq]; have := ha.hi; omega) hx (Nat.dvd_mul_right _ _)
  rwa [Nat.mul_div_cancel_left _ hd] at t

private theorem positive (h : value s.u s.v (p.atIndex k) = 0) :
    UnitProof.Holds (Check.truth s k) [⟨p,true⟩] :=
  ⟨⟨p,true⟩,by simp,by simpa [Check.truth] using h⟩

theorem test_sound (g : Rank.Star s.u s.v) (frame : Frame s A B r)
    (ha : Aligned s A B r k)
    (assumeGate : mode s ≠ 0 → value s.u s.v ((spot s i).atIndex k) = 0)
    {steps : List Step} (ok : test s i steps = true) : False := by
  have initial : ∀ ref c, input s i ref = some c → UnitProof.Holds (Check.truth s k) c := by
    intro ref c he
    simp only [input] at he
    split at he
    · split at he <;> try contradiction
      rename_i hp
      cases he
      apply positive
      rcases hp with h|h|h|h
      · exact ground ha (by decide) (q := 0) frame.top h
      · exact ground ha (by decide) frame.half h
      · exact ground ha (by decide) frame.third h
      exact ground ha (by decide) frame.sixth h
    split at he
    · split at he <;> try contradiction
      rename_i hm
      cases he
      exact positive (assumeGate hm)
    exact Check.standard_sound g he
  exact UnitProof.sound initial
    (by intro l; unfold Check.truth Literal.flip; cases e : l.positive <;> simp_all) ok

end IMark.Long.FourLane
