import IMark.Research.OddOrderWindow
import IMark.Research.OddOrderProjection

/-!
# Exact criteria on the outcome bit

On a fixed progression, resets recurring arbitrarily late are
necessary and sufficient for eventual forgetting of every outcome
seed. A uniform gap bound characterizes a uniform outcome delay.
Full numerical agreement implies the respective tests, without
asserting the converse for higher values.

For x = 1 both outcome classifications are independent of which
positive odd power of three is used as the common multiplier.
-/

namespace IMark.Long.OddOrder
open Sparse Tracks
variable {A x y j a b n k u v : Nat}

def Point (u v : Nat) := ∀ a, ∃ c, LocalBound u v a c
def Uniform (u v : Nat) := ∃ c, ∀ a, LocalBound u v a c

theorem point_of_full (h : Rank.Pointwise u v) : Point u v := by
  intro a
  obtain ⟨t,p⟩ := h a
  refine ⟨t,?_⟩
  intro f g hf hg m hm
  rw [p _ hf.1 _ (by omega),p _ hg.1 _ (by omega)]

theorem uniform_of_full (pos : 0 < u) (lt : u < v) (h : ∃ c, PaperBound u v c) :
    Uniform u v := by
  obtain ⟨c,p⟩ := h
  refine ⟨c,?_⟩
  intro a f g hf hg m hm
  rw [p.tail pos lt hf hg hm]

private theorem window_of_recurring (p : Recurring A x y) (b : Nat) :
    ∃ k, Window A x y b k := by
  have all (N : Nat) : ∃ k, ∀ r, r<N → r%6=3 → ∃ i ≤ k, Reset A x y (r+i*(x+y)) := by
    induction N with
    | zero => exact ⟨0,fun _ l => by omega⟩
    | succ N ih =>
      obtain ⟨k,w⟩ := ih
      by_cases row : N%6=3
      · obtain ⟨j,t⟩ := p N row
        refine ⟨k+j,?_⟩
        intro r l h
        by_cases e : r=N
        · exact ⟨j,by omega,by rwa [e]⟩
        obtain ⟨i,q,d⟩ := w r (by omega) h
        exact ⟨i,by omega,d⟩
      exact ⟨k,fun r l h => w r (by omega) h⟩
  obtain ⟨k,w⟩ := all (b+(x+y))
  exact ⟨k,fun r _ => w r⟩

namespace Pair

private theorem reach (g : Pair A x y j) (row : n%6=3)
    (cap : LocalBound (A*x) (A*y) (startAt A y (n+offset A x y j*(x+y))) k) :
    ∃ i ≤ offset A x y j + k, Reset A x y (n+i*(x+y)) := by
  have := g.facts
  have d : 6 ∣ offset A x y j*(x+y) := Nat.dvd_mul_left_of_dvd (by omega) _
  have l := Nat.le_mul_of_pos_right (offset A x y j) (show 0 < x+y by omega)
  obtain ⟨i,r,h⟩ := g.needs_reset g.prior (by unfold offset at *;omega) (by omega) cap
  exact ⟨offset A x y j + i,by omega,by rwa [Nat.add_mul,← Nat.add_assoc]⟩

theorem point_iff (g : Pair A x y j) : Point (A*x) (A*y) ↔ Recurring A x y := by
  constructor
  · intro pt n row
    obtain ⟨k,h⟩ := pt (startAt A y (n+offset A x y j*(x+y)))
    obtain ⟨i,_,d⟩ := g.reach row h
    exact ⟨i,d⟩
  intro p a
  obtain ⟨k,w⟩ := window_of_recurring p (a/A+offset A x y j)
  exact ⟨_,g.local_bound w⟩

theorem uniform_iff (g : Pair A x y j) : Uniform (A*x) (A*y) ↔ Bounded A x y := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨offset A x y j + k,fun n row => g.reach row (h _)⟩
  rintro ⟨k,w⟩
  exact ⟨cost A x y j k,fun _ => g.local_bound (fun r _ _ => w r)⟩

theorem full_needs (g : Pair A x y j) :
    (Rank.Pointwise (A*x) (A*y) → Recurring A x y) ∧
    ((∃ c, PaperBound (A*x) (A*y) c) → Bounded A x y) :=
  ⟨fun p => g.point_iff.mp (point_of_full p),
    fun p => g.uniform_iff.mp (uniform_of_full g.same.pos g.same.lt p)⟩

theorem same_outcomes (g : Pair A 1 y j) :
    (Point A (A*y) ↔ Point 3 (3*y)) ∧ (Uniform A (A*y) ↔ Uniform 3 (3*y)) := by
  have p : Pair 3 1 y 0 :=
    ⟨rfl,by decide,by decide,g.lt,by decide,g.equal,by decide,g.opposite⟩
  have e : Recurring A 1 y ↔ Recurring 3 1 y := by
    simp only [Recurring,g.resets]
  have l : Bounded A 1 y ↔ Bounded 3 1 y := by
    simp only [Bounded,g.resets]
  simpa only [Nat.mul_one] using And.intro
    ((g.point_iff.trans e).trans p.point_iff.symm) ((g.uniform_iff.trans l).trans p.uniform_iff.symm)

end Pair
end IMark.Long.OddOrder
