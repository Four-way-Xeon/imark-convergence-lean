import IMark.Research.LaneGrid

/-!
# A local test for gaps on two residues

For a positive d, the centre is d*(6*k+108/d+i). The test assumes
a zero after division by d and forbids zeros at the nearby offsets
±(3-u) modulo five. Division by one tests the centre itself.

The separate d = 0 mode starts instead from three prescribed zero
progressions in the (2,3) game. Its reference heap is 648*k.
-/

namespace IMark.Long.FlankGap

open Tracks ResidueHits

variable {s : LaneGrid.Check.Spec} {d i k u v A B x y r : Nat} {p : Point}

/-- The tests for the undivided centre use only seven positions each way. -/
def radius (u d : Nat) := if d = 1 then 7 else if u = 1 then 58 else 31

private def absent (s : LaneGrid.Check.Spec) (d i : Nat) (p : Point) : Prop :=
  p.a = d*6 ∧ p.b ≤ 108+d*i+radius s.u d ∧ 108+d*i ≤ p.b+radius s.u d ∧
    flank (3-s.u) p.b (108+d*i)

private instance (s : LaneGrid.Check.Spec) (d i : Nat) (p : Point) :
    Decidable (absent s d i p) := by unfold absent flank; infer_instance

private def present (s : LaneGrid.Check.Spec) (p : Point) : Prop :=
  (p.a = 648 ∧ p.b ≤ 4095 ∧ p.b%5 = 0) ∨
  (p.a = 324 ∧ 2*p.b ≤ 4095 ∧ (2*p.b)%5 = s.x) ∨
  (p.a = 216 ∧ 3*p.b ≤ 4095 ∧ (3*p.b)%5 = s.y)

private instance (s : LaneGrid.Check.Spec) (p : Point) :
    Decidable (present s p) := by unfold present; infer_instance

private def input (s : LaneGrid.Check.Spec) (d i ref : Nat) : Option Clause :=
  let p : Point := ⟨ref/8/4096,ref/8%4096⟩
  if ref%8 = 1 then
    if d = 0 then
      if present s p then some [⟨p,true⟩] else none
    else if absent s d i p then some [⟨p,false⟩] else none
  else if ref%8 = 7 ∧ d ≠ 0 then some [⟨⟨6,108/d+i⟩,true⟩]
  else LaneGrid.Check.standard s p (ref%8)

def test (s : LaneGrid.Check.Spec) (d i : Nat) := UnitProof.check (input s d i)

private theorem positive (hz : value s.u s.v (p.atIndex k) = 0) :
    UnitProof.Holds (LaneGrid.Check.truth s k) [⟨p,true⟩] :=
  ⟨⟨p,true⟩,by simp,by simpa [LaneGrid.Check.truth] using hz⟩

private theorem sound (g : Rank.Star s.u s.v)
    (pos : d = 0 → ∀ p, present s p → value s.u s.v (p.atIndex k) = 0)
    (neg : d ≠ 0 → ∀ p, absent s d i p → value s.u s.v (p.atIndex k) ≠ 0)
    (target : d ≠ 0 → value s.u s.v (6*k+(108/d+i)) = 0)
    {steps : List Step} (ok : test s d i steps = true) : False := by
  have initial : ∀ ref c, input s d i ref = some c →
      UnitProof.Holds (LaneGrid.Check.truth s k) c := by
    intro ref c he
    simp only [input] at he
    split at he
    · split at he
      · rename_i h
        split at he <;> try contradiction
        rename_i hp
        cases he
        exact positive (pos h _ hp)
      · rename_i h
        split at he <;> try contradiction
        rename_i hp
        cases he
        exact ⟨⟨_,false⟩,List.mem_singleton_self _,by
          simpa [LaneGrid.Check.truth] using neg h _ hp⟩
    split at he
    · rename_i ht
      cases he
      exact positive (p := ⟨6,108/d+i⟩) (target ht.2)
    exact LaneGrid.Check.standard_sound g he
  exact UnitProof.sound initial (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp_all) ok

theorem local_sound (g : Rank.Star u v) (hd : d ≠ 0)
    (hz : value u v (6*k+(108/d+i)) = 0)
    (gap : ∀ m, d*6*k+(108+d*i) ≤ m+radius u d → m ≤ d*6*k+(108+d*i)+radius u d →
      flank (3-u) m (d*6*k+(108+d*i)) → value u v m ≠ 0)
    {steps : List Step} (ok : test ⟨u,v,0,0,0⟩ d i steps = true) : False := by
  apply sound (s := ⟨u,v,0,0,0⟩) (k := k) g (fun h => (hd h).elim) _ (fun _ => hz) ok
  intro _ p h
  simp only [absent] at h
  unfold Point.atIndex
  rw [h.1]
  exact gap _ (by omega) (by omega) (by unfold flank at *; omega)

theorem triple_sound (hw : A+7340 ≤ B)
    (top : Bands.Full 2 3 1 A B r)
    (half : Bands.Full 2 3 2 A B (r+x))
    (third : Bands.Full 2 3 3 A B (r+y))
    {steps : List Step} (ok : test ⟨2,3,x,y,0⟩ 0 0 steps = true) : False := by
  let k := A/648+1+(2*r+5-(A/648+1)%5)%5
  have lo : A ≤ 648*k := by unfold k; omega
  have hi : 648*k+4095 ≤ B := by unfold k; omega
  have eq : (648*k)%5 = r%5 := by unfold k; omega
  apply sound (s := ⟨2,3,x,y,0⟩) (k := k) (.inr ⟨rfl,rfl⟩) _
    (fun h => (h rfl).elim) (fun h => (h rfl).elim) ok
  intro _ p h
  simp only [present] at h
  unfold Point.atIndex
  rcases h with h|h|h
  · rw [h.1]
    simpa only [Nat.div_one] using top (648*k+p.b) (by omega) (by omega) (by omega) (by omega)
  · rw [h.1]
    have h := half (648*k+2*p.b) (by omega) (by omega) (by omega) (by omega)
    rwa [show (648*k+2*p.b)/2 = 324*k+p.b by omega] at h
  · rw [h.1]
    have h := third (648*k+3*p.b) (by omega) (by omega) (by omega) (by omega)
    rwa [show (648*k+3*p.b)/3 = 216*k+p.b by omega] at h

end IMark.Long.FlankGap
