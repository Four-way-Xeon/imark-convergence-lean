import IMark.Research.OppositeAffine
import IMark.Research.ThirdAffine
import IMark.Research.OddRank

/-!
# Extinction of top-row even zeros for coprime reduced steps

A missing zero propagates by each of two affine maps on residues.
The two maps are permutations and their difference generates the
entire group of residues, so every exceptional progression has a
missing zero. Retreat then eliminates every sufficiently late even
zero. The resulting true labels supply the open and shut positions
of the 108-residue rank.
-/

namespace IMark.Long.Opposite

open Tracks OddPulse

variable {A x y k h n B : Nat}

structure Ready (A x y k B : Nat) : Prop where
  late : startAt A x y k ≤ B
  large : y ≤ B
  win : ∀ n, B ≤ n → 2 ∣ n → ¬Z A x y n

theorem Game.split (g : Game A x y k h) : Split x y := by
  have := g.facts
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem Game.good (g : Game A x y k h) : Good x y := by
  have := g.facts
  unfold Good
  omega

theorem Game.missing (g : Game A x y k h) (cop : Nat.Coprime x y) :
    ∀ r, Miss A x y k h r := by
  have := g.facts
  have odd : h%2 = 1 := by omega
  apply ThirdAffine.all (by omega) g.lt (ThirdAffine.coprime odd g.reduced)
    (ThirdAffine.generator odd g.sum g.lt cop) _ _ _ g.seed
  · intro m n eq z
    unfold Miss at *
    rwa [eq] at z
  · exact fun _ => g.spread (.inl rfl)
  exact fun _ => g.spread (.inr rfl)

theorem Game.of_missing (g : Game A x y k h) (all : ∀ r, Miss A x y k h r) :
    ∃ B, Ready A x y k B := by
  have := g.facts
  obtain ⟨M,w⟩ := g.dry (ThirdAffine.coprime12 (by omega) g.reduced) all
  exact ⟨M+y+startAt A x y k,by omega,by omega,fun _ l => w _ (by omega)⟩

theorem Game.extinct (g : Game A x y k h) (cop : Nat.Coprime x y) :
    ∃ B, Ready A x y k B := g.of_missing (g.missing cop)

theorem Ready.open_zero (r : Ready A x y k B) (g : Game A x y k h)
    (late : 9*(B+y) ≤ n) (op : Open n) : Z A x y n := by
  obtain ⟨odd,level⟩ := op
  have := g.facts
  have := r.late
  apply (g.zero (by omega)).mpr
  refine ⟨r.win _ (by omega) (by omega),r.win _ (by omega) (by omega),?_⟩
  intro gate
  rcases gate_cases gate with ⟨e,_⟩|⟨_,z⟩
  · exact g.odds odd e
  rcases level with unit|⟨nine,high⟩
  · exact (g.prior (by omega) unit).2 odd z
  have p : Z A x y (n/9) := by
    apply Classical.byContradiction
    intro bad
    rcases g.cause (by omega) (by omega) (by omega) bad with l|l
    · exact r.win _ (by omega) (by omega) l
    exact r.win _ (by omega) (by omega) l
  rw [Nat.mul_div_assoc _ (by omega : 3 ∣ n)] at z
  exact g.avoid (by omega) (.inr rfl) (by unfold Z; rwa [show 3*(n/9) = n/3 by omega]) p

theorem Ready.shut_gate (r : Ready A x y k B) (g : Game A x y k h)
    (late : 18*(B+y) ≤ n) (sh : Shut n) :
    0 ∈ divValues (A*x) (A*y) (A*n) := by
  have op : Open (n/2) := by unfold Open Shut Level at *; omega
  have := g.lt
  exact List.mem_map.mpr ⟨A*(n/2),mem_divisions.mpr
    ⟨2,by decide,by decide,Nat.mul_pos g.size (by omega),
      Nat.dvd_mul_left_of_dvd sh.1 _,Nat.mul_div_assoc _ sh.1⟩,
    r.open_zero g (by omega) op⟩

end IMark.Long.Opposite
