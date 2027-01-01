import IMark.Research.PulseSparseModel
import IMark.Research.PulseOddLimit

/-!
# Both colours of a sparse one-bit observation

The true colour occurs on arbitrarily large smooth squares exactly
when the underlying sample does. Arbitrarily large squares of the
false colour are equivalent to unbounded projection weight. These
are separate predicates and are not assumed to be complementary.
An entire progression in either colour suffices to decide the
uniform-bound question.
-/

namespace IMark.Long.Pulse

open Rank GrowthSquare
open SmoothDrop (Seen)

variable {u v n i j d : Nat}

theorem positive_iff (g : Star u v) : Thick (Probe u) ↔ Thick (Seen u) := by
  refine ⟨?_,fun h => h.mono (fun _ z => Or.inl z)⟩
  intro h N
  obtain ⟨x,hx,all⟩ := h (N+8)
  refine ⟨9*place x 3 0,by have := pos hx 3 0; omega,?_⟩
  intro i j hi hj
  rw [show place (9*place x 3 0) i j = 9*place (place x 3 0) i j by unfold place; ac_rfl,
    move,Nat.add_zero j]
  apply raw_nine (by unfold Star at g; omega)
  · rw [up_two,up_two,up_two]
    have := pos hx i j
    omega
  intro a b ha hb
  rw [move]
  exact all _ _ (by omega) (by omega)

theorem signal_iff (g : Star u v) : Thick (Signal u) ↔ Thick (ScaleChange.Rare u) := by
  refine ⟨?_,fun h => h.mono (fun _ z => Or.inl z)⟩
  intro h N
  obtain ⟨x,hx,all⟩ := h (N+4)
  refine ⟨9*x,by omega,?_⟩
  intro i j hi hj
  rw [show place (9*x) i j = 9*place x i j by unfold place; ac_rfl]
  apply at_nine (by unfold Star at g; omega) (pos hx i j)
  intro a b ha hb
  rw [move]
  exact all _ _ (by omega) (by omega)

/-- A missed observation and its missed double exclude both offsets. -/
theorem two_misses (h : ¬ Probe u n) (next : ¬ Probe u (2*n)) :
    ¬ Seen u n ∧ ¬ Seen u (n+SmoothDrop.step u) :=
  ⟨fun z => h (.inl z),fun z => h (.inr ⟨z,fun t => next (.inl t)⟩)⟩

theorem negative_iff (g : Star u v) :
    Thick (fun x => ¬ Probe u x) ↔ OffsetGrid.Unbounded u v := by
  constructor
  · intro h
    apply (SmoothDrop.quiet_iff g).mp
    intro N
    obtain ⟨x,hx,all⟩ := h (N+1)
    refine ⟨x,hx,?_⟩
    intro i j hi hj bad
    have next := all (i+1) j (by omega) (by omega)
    rw [up_two] at next
    obtain ⟨a,b⟩ := two_misses (all i j (by omega) (by omega)) next
    exact bad.elim (fun e => a e.1) (fun e => b e.1)
  intro high N
  obtain ⟨x,hx,all⟩ := SmoothDrop.blank g high N (3-u)
  refine ⟨x,hx,?_⟩
  intro i j hi hj hit
  rcases hit with h|⟨h,_⟩
  · exact all i j hi hj 0 (by omega) (by simpa using h)
  exact all i j hi hj (3-u) (Nat.le_refl _) h

def On (u d : Nat) := ∀ m, 0 < m → Probe u (d*m)
def Off (u d : Nat) := ∀ m, 0 < m → ¬ Probe u (d*m)

theorem Off.high (g : Star u v) (hd : 0 < d) (h : Off u d) : OffsetGrid.Unbounded u v := by
  apply (negative_iff g).mp
  intro N
  refine ⟨d,hd,?_⟩
  intro i j _ _
  rw [place,Nat.mul_comm]
  exact h _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem On.multiples (g : Star u v) (hd : 0 < d) (h : On u d) (hn : 0 < n) :
    ScaleChange.Rare u (9*d*n) := by
  rw [Nat.mul_assoc]
  apply at_nine (by unfold Star at g; omega) (Nat.mul_pos hd hn)
  intro i j _ _
  rw [← probe_five,show 5*place (d*n) i j = d*(5*place n i j) by unfold place; ac_rfl]
  exact h _ (Nat.mul_pos (by decide) (pos hn i j))

theorem On.line (g : Star u v) (hd : 0 < d) (h : On u d) :
    ∃ b, 0 < b ∧ SeedLine u b := by
  have each := fun n (hn : 0 < n) => h.multiples g hd hn
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have full : Left.Full (9*d) := each
    obtain ⟨b,hb,t,o,all⟩ := (full.line (by omega)).odd_step (by omega)
    refine ⟨b,hb,?_⟩
    intro x hx
    rw [show 30*(b*x) = b*(30*x) by ac_rfl]
    exact all.seed hb t o (by omega)
  refine ⟨6^7*(9*d),by omega,?_⟩
  intro x hx
  have all : Everywhere (Mark 2) (30*(9*d*x)) (1+10) := by
    intro i j _ _
    rw [show place (30*(9*d*x)) i j = 30*(9*d*place x i j) by unfold place; ac_rfl,
        marked]
    exact each _ (pos hx i j)
  have start := seed_square (N := 1) (.inr rfl)
    (Nat.mul_pos (by decide : 0 < 30) (Nat.mul_pos (by omega) hx)) all
  have e := start 0 0 (by decide) (by decide)
  rwa [show 30*(6^7*(9*d)*x) = place (place (30*(9*d*x)) 7 7) 0 0 by
    simp only [place,Nat.pow_zero,Nat.one_mul]
    rw [← Nat.mul_pow]
    ac_rfl]

theorem On.uniform (g : Star u v) (hd : 0 < d) (h : On u d) :
    ∃ c, PaperBound u v c := by
  obtain ⟨_,hb,line⟩ := h.line g hd
  exact ⟨_,line.uniform g hb⟩

theorem Off.no_uniform (g : Star u v) (hd : 0 < d) (h : Off u d) :
    ¬ ∃ c, PaperBound u v c :=
  (GrowthWeight.unbounded_consequences g (h.high g hd)).1

end IMark.Long.Pulse
