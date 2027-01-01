import IMark.Research.GapExpansionStars
import IMark.Research.Neighbours23Uniform

/-!
# Seeing only three gates in the second game

One bit at x records the conjunction of the three blockers at heaps
6x+32 through 6x+34. Recognition of the entire outcome word is
unnecessary if these bits admit an empty-block rule and occur on
arbitrarily large smooth rectangles.
-/

namespace IMark.Long.Neighbours23

open IMark.Gaps

variable {x b r : Nat}

private theorem star : Rank.Star 2 3 := .inr ⟨rfl,rfl⟩

theorem deep_iff_observation : Deep true ↔ Rank.Observation.Deep 2 3 := by
  have one : Z 1 := by decide +kernel
  constructor
  · intro h k
    obtain ⟨x,hx,_,c⟩ := h.copies true 0 (k+1) 2
    refine ⟨x,hx,?_⟩
    intro i j hi hj
    exact (c i j hi (by omega) 1 (by decide) (by decide)).mpr one
  intro h k
  obtain ⟨x,hx,m⟩ := h k
  have cp : Copies x k 2 := by
    intro i j hi hj t ht lt
    rw [show t = 1 by omega]
    exact iff_of_true (m i j (by omega) hj) one
  exact ⟨_,cp.patch hx⟩

def gateBit (x : Nat) : Bool :=
  Rank.block 2 3 0 (6*x+32) && Rank.block 2 3 0 (6*x+33) && Rank.block 2 3 0 (6*x+34)

private theorem gate (n : Nat) (hn : 0 < n) :
    Rank.block 2 3 0 n = true ↔ (2 ∣ n ∧ Z (n/2)) ∨ (3 ∣ n ∧ Z (n/3)) := by
  have hit : Rank.block 2 3 0 n = true ↔ 0 ∈ divValues 2 3 n := by simp [Rank.block]
  rw [hit]
  refine ⟨Tracks.gate_cases,?_⟩
  have shut (d : Nat) (hd : d = 2 ∨ d = 3) (h : d ∣ n ∧ Z (n/d)) :
      0 ∈ divValues 2 3 n := List.mem_map.mpr
    ⟨n/d,mem_divisions.mpr ⟨d,by simp [hd],by omega,hn,h.1,rfl⟩,h.2⟩
  exact fun h => Or.elim h (shut 2 (.inl rfl)) (shut 3 (.inr rfl))

theorem gateBit_iff (x : Nat) :
    gateBit x = true ↔ Z (3*x+16) ∧ Z (2*x+11) ∧ Z (3*x+17) := by
  simp only [gateBit,Bool.and_eq_true,gate _ (by omega : 0 < 6*x+32),
    gate _ (by omega : 0 < 6*x+33),gate _ (by omega : 0 < 6*x+34)]
  rw [show (6*x+32)/2 = 3*x+16 by omega,show (6*x+33)/3 = 2*x+11 by omega,
    show (6*x+34)/2 = 3*x+17 by omega]
  omega

theorem Deep.many_gates (h : Deep true) : Rank.Observation.Many (fun x => gateBit x = true) := by
  intro D A
  obtain ⟨x,hx,sq⟩ := h.rectangles (by decide : 0 < 1) 1 18 D A
  refine ⟨x,hx,?_⟩
  intro i j hi hj
  have hit := (sq i j hi hj).three_gates
  simpa only [gateBit,Bool.and_eq_true,Nat.one_mul,and_assoc] using hit

theorem bound_of_gates (h : Bounded gateBit r) : PaperBound 2 3 (12*r+749) := by
  rw [show 12*r+749 = 2*(6*r+32)+685 by omega]
  apply Rank.bound_of_zero23
  intro a
  obtain ⟨x,lo,hi,hit⟩ := h (a/6)
  have three : Rank.Reset 2 3 (Rank.block 2 3 0) (6*x+29) 3 := by
    rw [Rank.Observation.triple]
    simpa only [gateBit,Bool.and_eq_true,Nat.add_assoc,Nat.reduceAdd,and_assoc] using hit
  exact ((Rank.reset_iff star).mp three).extend (by omega) (by omega)

theorem gates_no_geometric (many : Rank.Observation.Many (fun x => gateBit x = true))
    (hb : 1 < b) : ¬ GeometricGaps gateBit b := by
  apply Rank.Observation.no_geometric_of_many (R := 0) hb
  intro D A
  obtain ⟨x,hx,m⟩ := many D A
  exact ⟨x,hx,fun i j hi hj => ⟨0,Nat.le_refl _,m i j hi hj⟩⟩

/-- This hypothesis concerns a single conjunction of three observations.
No automaticity is used. -/
theorem bound_of_gate_rule (many : Rank.Observation.Many (fun x => gateBit x = true))
    (hb : 1 < b) {k l A : Nat} (lt : k < l) (h : Expands gateBit b k l A) :
    PaperBound 2 3 (12*(b^k*(A+2))+749) :=
  bound_of_gates (h.bounded_of_no_geometric hb lt (gates_no_geometric many hb))

theorem Deep.gate_splits (h : Deep true) (hb : 1 < b)
    (no : ¬ ∃ c, PaperBound 2 3 c) : Splits gateBit b := by
  apply not_rule_iff.mp
  rintro ⟨_,_,_,lt,rule⟩
  exact no ⟨_,bound_of_gate_rule h.many_gates hb lt rule⟩

theorem automatic_gates (many : Rank.Observation.Many (fun x => gateBit x = true))
    (aut : Gaps.Automatic gateBit) : ∃ c, PaperBound 2 3 c := by
  obtain ⟨b,_,hb,M,reads⟩ := aut
  rcases M.dichotomy hb reads with bound|gap
  · exact ⟨_,bound_of_gates bound⟩
  exact False.elim (gates_no_geometric many hb gap)

end IMark.Long.Neighbours23
