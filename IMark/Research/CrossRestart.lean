import IMark.Research.CrossLocal
import IMark.Research.OneBitIntervals

/-!
# Two endpoints turn 40 restart tests into one joint observation

For each game, take four starts at offsets 30 to 33 and four more
at 66 to 69. If each group has a split at a fixed delay, the intervening
32 split flags come from a single pair of trajectories. The same
delay is used within each game, but the two games are independent.
-/

namespace IMark.Long.Cross.Restart

open Rank SplitCount

variable {u v a b c d e m : Nat} {f : Nat → Nat}

def Error (u v : Nat) (f : Nat → Nat) (m : Nat) :=
  ¬ (f m = 0 ↔ value u v m = 0)

def Split (u v a d : Nat) := OneBit.Split u v a (a+d)

def Active (u v a d : Nat) :=
  (∃ j, j < 4 ∧ Split u v (a+30+j) d) ∧ (∃ j, j < 4 ∧ Split u v (a+66+j) d)

def Ready (a d : Nat) := 74 ≤ d ∧ 108 ≤ a+d ∧ 36 ∣ a+d

private theorem bits :
    Error u v f m ↔ bit 0 f m ≠ bit 0 (value u v) m := by
  rw [ne_eq,Bool.eq_iff_iff]
  simp only [Error,bit,decide_eq_true_eq]

private theorem later (hf : Follows u v a f) (le : a ≤ c) : Follows u v c f :=
  fun i hi => hf _ (by omega)

/-- Once the rank is at most two, one disagreement at m turns the
existential split test into comparison with a designated trajectory. -/
theorem read (g : Star u v) (hf : Follows u v a f) (hc : a ≤ c)
    (bad : Error u v f m) (late : c+35 ≤ m) (hd : 35 ≤ d) :
    Split u v c d ↔ Error u v f (c+d) := by
  constructor
  · rintro ⟨z,hz,wrong⟩
    apply bits.mpr
    intro same
    have trueTrack := zero_tracks (real_follows g.pos.1 g.pos.2 c)
    exact bits.mp bad (OneBit.read_two (OneBit.rank g)
      (zero_tracks hz) trueTrack (zero_tracks (later hf hc)) trueTrack
      (by omega : c+35 ≤ c+d) late (bits.mp wrong) same)
  exact fun wrong => ⟨f,later hf hc,wrong⟩

theorem Active.panel (h : Active u v a d) (g : Star u v) (r : Ready a d) :
    ∃ x : Pair u v, ¬ x.Stable 62 ∧
      ∀ j, j < 32 → (x.flag j = true ↔ Split u v (a+34+j) d) := by
  obtain ⟨⟨i,hi,f,hf,bad⟩,j,hj,far⟩ := h
  obtain ⟨hd,large,align⟩ := r
  have small : v ≤ 4 := by unfold Star at g; omega
  have last : Error u v f (a+66+j+d) :=
    (read g hf (by omega : a+30+i ≤ a+66+j) bad (by omega) (by omega : 35 ≤ d)).mp far
  let x : Pair u v := ⟨a+30+i,a+d,large,align,by omega,f,value u v,hf,
    real_follows g.pos.1 g.pos.2 _⟩
  refine ⟨x,fun same => last (same _ (by change a+d+62 ≤ _; omega)),?_⟩
  intro k hk
  rw [Pair.flag,decide_eq_true_eq]
  change Error u v f (a+d+34+k) ↔ _
  rw [show a+d+34+k = a+34+k+d by omega]
  exact (read g hf (by omega) last (by omega) (by omega)).symm

/-- A quiet group of four starts already identifies a true history. -/
theorem idle (g : Star u v) (h : ¬ Active u v a d)
    (hf : Follows u v a f) : SameFrom f (value u v) (a+d+66) := by
  have quiet (w : Nat) (le : w ≤ 66)
      (no : ¬ ∃ i, i < 4 ∧ Split u v (a+w+i) d) : SameFrom f (value u v) (a+d+66) := by
    have small : v ≤ 4 := by unfold Star at g; omega
    have all : SameFrom f (value u v) (a+d+w) := by
      apply history g.pos.1 g.pos.2 hf (real_follows g.pos.1 g.pos.2 a) (by omega)
      intro j hj
      apply Classical.byContradiction
      intro bad
      exact no ⟨j,by omega,f,later hf (by omega),by rwa [show a+w+j+d=a+d+w+j by omega]⟩
    exact all.later (by omega)
  by_cases left : ∃ j, j < 4 ∧ Split u v (a+30+j) d
  · exact quiet 66 (by decide) (fun right => h ⟨left,right⟩)
  exact quiet 30 (by decide) left

def Sub (u v w z a b d e : Nat) :=
  ∀ j, j < 40 → Split u v (a+30+j) d → Split w z (b+30+j) e

private theorem inheritEnds {w z : Nat} (s : Sub u v w z a b d e)
    (h : Active u v a d) : Active w z b e := by
  obtain ⟨⟨i,hi,left⟩,j,hj,right⟩ := h
  refine ⟨⟨i,hi,s i (by omega) left⟩,j,hj,?_⟩
  have hit := s (36+j) (by omega)
  rw [show a+30+(36+j)=a+66+j by omega,show b+30+(36+j)=b+66+j by omega] at hit
  exact hit right

/-- Even one-sided inclusion of the 40 split flags forces the
corresponding game to forget its seed. -/
theorem first (ra : Ready a d) (rb : Ready b e) (s : Sub 1 4 2 3 a b d e) :
    ¬ Active 1 4 a d := by
  intro h
  obtain ⟨x,hx,fx⟩ := h.panel (.inl ⟨rfl,rfl⟩) ra
  obtain ⟨y,_,fy⟩ := (inheritEnds s h).panel (.inr ⟨rfl,rfl⟩) rb
  obtain ⟨j,hj,yes,no⟩ := left_only hx y
  have hit := s (4+j) (by omega)
  rw [show a+30+(4+j)=a+34+j by omega,show b+30+(4+j)=b+34+j by omega] at hit
  exact Bool.noConfusion (no.symm.trans ((fy j hj).mpr (hit ((fx j hj).mp yes))))

theorem second (ra : Ready a d) (rb : Ready b e) (s : Sub 2 3 1 4 b a e d) :
    ¬ Active 2 3 b e := by
  intro h
  obtain ⟨y,hy,fy⟩ := h.panel (.inr ⟨rfl,rfl⟩) rb
  obtain ⟨x,_,fx⟩ := (inheritEnds s h).panel (.inl ⟨rfl,rfl⟩) ra
  obtain ⟨j,hj,no,yes⟩ := right_only x hy
  have hit := s (4+j) (by omega)
  rw [show a+30+(4+j)=a+34+j by omega,show b+30+(4+j)=b+34+j by omega] at hit
  exact Bool.noConfusion (no.symm.trans ((fx j hj).mpr (hit ((fy j hj).mp yes))))

theorem both (ra : Ready a d) (rb : Ready b e)
    (ha : Active 1 4 a d) (hb : Active 2 3 b e) :
    ∃ j, j < 32 ∧ Split 1 4 (a+34+j) d ∧ Split 2 3 (b+34+j) e := by
  obtain ⟨x,hx,fx⟩ := ha.panel (.inl ⟨rfl,rfl⟩) ra
  obtain ⟨y,hy,fy⟩ := hb.panel (.inr ⟨rfl,rfl⟩) rb
  obtain ⟨j,hj,e₁,e₂⟩ := simultaneous hx hy
  exact ⟨j,hj,(fx j hj).mp e₁,(fy j hj).mp e₂⟩

end IMark.Long.Cross.Restart
