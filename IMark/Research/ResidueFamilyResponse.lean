import IMark.Research.ResidueFamilyOptimal

/-!
# What a phase reset forgets

Read a fixed local block. At its right endpoint consider the *whole
function* taking any nonempty future blocking word to its last output.
This retains exactly as much information as the future output stream
under every possible continuation, by taking prefixes.

The seven-state test for {1,4} identifies these functions on all
four-bit histories without adjacent ones. Three arbitrary updates put
every history in this domain. The five-state test for {2,3} identifies
these functions on all eight histories from the start. A reset can
occur before the already stored windows agree.

The equivalences hold for arbitrary local blocks and arbitrary future
inputs. For a genuine local block the dictionary theorems give an
explicit test for the left-hand sides.
-/

namespace IMark.Long.Prediction

open Rank

variable {a L x y : Nat} {B p q : Nat → Bool}

/-- For the two rows the admissible memories are respectively the
eight four-bit windows without adjacent ones and all three-bit windows. -/
def Allowed (u v x : Nat) := x < 2^v ∧ (u = 1 → SevenPhase.valid x = true)

/-- No continuation can distinguish any two admissible incoming memories. -/
def Forgets (u v : Nat) (w : List Bool) : Prop :=
  ∀ x y, Allowed u v x → Allowed u v y →
    response u v (feed u v x w) = response u v (feed u v y w)

/-- Equivalent formulation using arbitrary traces on an interval. -/
private theorem trace_iff {u v : Nat} (g : Star u v) (B : Nat → Bool) (a L : Nat) :
    Forgets u v (letters B v a L) ↔
      ∀ p q, Tracks u v a B p → Tracks u v a B q →
        Allowed u v (frame u p a) → Allowed u v (frame u q a) →
        response u v (frame u p (a+L)) = response u v (frame u q (a+L)) := by
  constructor
  · intro h p q hp hq hx hy
    rw [← feed_letters g hp, ← feed_letters g hq]
    exact h _ _ hx hy
  · intro h x y hx hy
    have hp := fromBits_tracks g B a x
    have hq := fromBits_tracks g B a y
    have ht := h _ _ hp hq
    rw [← feed_letters g hp, ← feed_letters g hq,
      fromBits_frame g hx.1, fromBits_frame g hy.1] at ht
    exact ht hx hy

theorem reset14_iff (B : Nat → Bool) (a L : Nat) :
    SevenPhase.Reset B (a+4) L ↔ Forgets 1 4 (letters B 4 a L) := by
  rw [trace_iff SevenPhase.row]
  constructor
  · intro h p q hp hq hx hy
    obtain ⟨vx,ex⟩ := SevenPhase.run_eq hp (Nat.le_refl _) (hx.2 rfl) L
    obtain ⟨vy,ey⟩ := SevenPhase.run_eq hq (Nat.le_refl _) (hy.2 rfl) L
    apply (seven_exact (frame_lt SevenPhase.row _ _) (frame_lt SevenPhase.row _ _) vx vy).mpr
    exact ex.trans ((h _ _).trans ey.symm)
  · intro h s t
    obtain ⟨p,hp,hx,es⟩ := SevenPhase.realize a B s
    obtain ⟨q,hq,hy,et⟩ := SevenPhase.realize a B t
    obtain ⟨vx,ex⟩ := SevenPhase.run_eq hp (Nat.le_refl _) hx L
    obtain ⟨vy,ey⟩ := SevenPhase.run_eq hq (Nat.le_refl _) hy L
    have he := h _ _ hp hq ⟨frame_lt SevenPhase.row _ _,fun _ => hx⟩
      ⟨frame_lt SevenPhase.row _ _,fun _ => hy⟩
    rw [← es, ← et, ← ex, ← ey]
    exact (seven_exact (frame_lt SevenPhase.row _ _) (frame_lt SevenPhase.row _ _) vx vy).mp he

private theorem row23 : Star 2 3 := .inr ⟨rfl,rfl⟩

private theorem phase_of_frame (p : Nat → Bool) (a : Nat) :
    Triples.phase (Triples.tag (a+3)) ((frame 2 p a).testBit 2)
      ((frame 2 p a).testBit 1) ((frame 2 p a).testBit 0) = Triples.current p (a+3) := by
  have h : ∀ x y z : Bool, (pack false x y z).testBit 2 = x ∧
      (pack false x y z).testBit 1 = y ∧ (pack false x y z).testBit 0 = z := by
    decide +kernel
  obtain ⟨hx,hy,hz⟩ := h (p a) (p (a+1)) (p (a+2))
  simp only [frame, ite_eq_right (by decide : ¬ 2 = 1), hx, hy, hz, Triples.current,
    Nat.add_sub_cancel, show a+3-2 = a+1 by omega, show a+3-1 = a+2 by omega]

theorem reset23_iff (B : Nat → Bool) (a L : Nat) :
    Triples.Hit (Triples.letters B (a+3) L) ↔ Forgets 2 3 (letters B 3 a L) := by
  rw [Triples.hit_iff_common, trace_iff row23]
  have eq (p q : Nat → Bool) :
      response 2 3 (frame 2 p (a+L)) = response 2 3 (frame 2 q (a+L)) ↔
        Triples.current p (a+3+L) = Triples.current q (a+3+L) := by
    rw [five_exact (frame_lt row23 _ _) (frame_lt row23 _ _) (Triples.tag (a+L+3)),
      phase_of_frame, phase_of_frame, show a+L+3 = a+3+L by omega]
  constructor
  · exact fun h p q hp hq _ _ => (eq p q).mpr (h p q hp hq)
  · intro h p q hp hq
    exact (eq p q).mp (h p q hp hq ⟨frame_lt row23 _ _,by simp⟩ ⟨frame_lt row23 _ _,by simp⟩)

end IMark.Long.Prediction
