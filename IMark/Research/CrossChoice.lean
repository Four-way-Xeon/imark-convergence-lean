import IMark.Research.CrossDiagonal
import IMark.Research.MaskMinimum

/-!
# Computing restart splits with fixed probes

The Boolean tests read only the shared division blockers. They do
not need the actual outcome at the test position. Every numerical
prediction is represented at the target, and each probe has a
numerical realization, legal whenever the restart is at least v.
-/

namespace IMark.Long.Cross.Restart

open Rank MaskBasis

variable {u v a d i m s : Nat} {f : Nat → Nat}

def seed (u : Nat) := if u = 1 then 0 else 1

def state (u v a d s : Nat) :=
  feed u v s (letters (block u v 0) v a d)

def result (u v a d s : Nat) := (state u v a d s).testBit (v-1)

/-- Can any probe change the output relative to the first probe? -/
def alert (u v a d : Nat) :=
  (probes u).any (fun s => result u v a d s != result u v a d (seed u))

theorem seed_mem (g : Star u v) : seed u ∈ probes u := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem state_frame (g : Star u v) (hi : i < 2^v) (a d : Nat) :
    state u v a d i = frame u (OneBit.run u v a i) (a+d) := by
  have e := feed_letters (k := d) g (fromBits_tracks g (block u v 0) a i)
  rwa [fromBits_frame g hi] at e

private theorem oldest (g : Star u v) (p : Nat → Bool) (a : Nat) :
    (frame u p a).testBit (v-1) = p a := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide +kernel : ∀ x y z w : Bool, (pack x y z w).testBit 3 = x) _ _ _ _
  exact (by decide +kernel : ∀ y z w : Bool, (pack false y z w).testBit 2 = y) _ _ _

theorem result_run (g : Star u v) (hi : i < 2^v) (a d : Nat) :
    result u v a d i = OneBit.run u v a i (a+d) := by
  rw [result,state_frame g hi,oldest g]

/-- A numerical realization of a packed seed. -/
def probe (u v a s m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a+v ≤ m then
    mex (probe u v a s (m-v) :: probe u v a s (m-u) :: divValues u v m)
  else if s.testBit (a+v-1-m) then 0 else 1
termination_by m
decreasing_by all_goals omega

theorem follows (g : Star u v) (a s : Nat) : Follows u v a (probe u v a s) := by
  intro m hm
  rw [probe,ite_eq_left ⟨g.pos.1,g.pos.2,hm⟩]

theorem legal (g : Star u v) (ha : v ≤ a) (s : Nat) : Legal u v a (probe u v a s) := by
  refine ⟨follows g a s,?_⟩
  intro m lo hi
  have := g.pos
  rw [probe,ite_eq_right (by omega)]
  simp only [moves,ite_eq_left (show 0 < v ∧ v ≤ m by omega),List.length_cons]
  split <;> omega

theorem probe_bits (g : Star u v) (a s m : Nat) :
    bit 0 (probe u v a s) m = OneBit.run u v a s m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have := g.pos
    by_cases late : a+v ≤ m
    · rw [zero_tracks (follows g a s) m late,OneBit.run,fromBits_tracks g _ _ _ m late,
        ih (m-u) (by omega),ih (m-v) (by omega)]
    rw [bit,probe,OneBit.run,fromBits,ite_eq_right (by omega : ¬(0 < u ∧ u < v ∧ a+v ≤ m)),
      ite_eq_right (by omega : ¬(0 < u ∧ u < v ∧ a+v ≤ m))]
    cases s.testBit (a+v-1-m) <;> rfl

theorem represented (g : Star u v) (hf : Follows u v a f) (d : Nat) :
    ∃ i ∈ probes u, result u v a d i = bit 0 f (a+d) := by
  obtain ⟨i,hi,e⟩ := (detects g d).2 _ (letters_length (block u v 0) a v d)
    _ (frame_lt g (bit 0 f) a)
  refine ⟨i,hi,e.trans ?_⟩
  change result u v a d (frame u (bit 0 f) a) = _
  rw [result_run g (frame_lt g _ _),OneBit.of_mask g (zero_tracks hf) (by omega)]

private theorem compare :
    bit 0 f m = OneBit.trueBit u v m ↔ (f m = 0 ↔ value u v m = 0) := by
  rw [Bool.eq_iff_iff]
  simp only [OneBit.trueBit,bit,decide_eq_true_eq]

theorem alert_iff (g : Star u v) : alert u v a d = true ↔ Split u v a d := by
  rw [alert,List.any_eq_true]
  simp only [bne_iff_ne]
  constructor
  · rintro ⟨s,hs,ne⟩
    apply Classical.byContradiction
    intro no
    have forced (i : Nat) (hi : i ∈ probes u) :
        result u v a d i = OneBit.trueBit u v (a+d) := by
      rw [result_run g (small g _ hi),← probe_bits g,compare]
      exact Classical.byContradiction (fun bad => no ⟨_,follows g a i,bad⟩)
    exact ne ((forced _ hs).trans (forced _ (seed_mem g)).symm)
  rintro ⟨f,hf,bad⟩
  obtain ⟨i,hi,ei⟩ := represented g hf d
  obtain ⟨j,hj,ej⟩ := represented g (real_follows g.pos.1 g.pos.2 a) d
  by_cases h : result u v a d i = result u v a d (seed u)
  · exact ⟨j,hj,fun e => bad (compare.mp (ei.symm.trans (h.trans (e.symm.trans ej))))⟩
  exact ⟨i,hi,h⟩

/-- At starts at least v the probes also decide the version with
legal numerical seeds. -/
theorem alert_legal (g : Star u v) (ha : v ≤ a) :
    alert u v a d = true ↔ ∃ f, Legal u v a f ∧ Error u v f (a+d) := by
  constructor
  · intro h
    obtain ⟨f,hf,bad⟩ := (alert_iff g).mp h
    obtain ⟨i,hi,e⟩ := represented g hf d
    rw [result_run g (small g _ hi),← probe_bits g] at e
    exact ⟨_,legal g ha i,fun same => bad (compare.mp (e.symm.trans (compare.mpr same)))⟩
  rintro ⟨f,hf,bad⟩
  exact (alert_iff g).mpr ⟨f,hf.1,bad⟩

end IMark.Long.Cross.Restart
