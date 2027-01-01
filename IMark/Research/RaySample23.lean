import IMark.Research.RayRead23
import IMark.Research.RaySample

/-!
# A shorter linear test for the second game

The factor-three interval reads only heaps 10*n-1. Together with
the initial check of central heaps this removes the need to compare
all five residue classes in the larger reconstruction window.
-/

namespace IMark.Long.SparseWaves.RayCode23.Short

open Read (actual Z)

variable {S : Nat → Prop} {m N n : Nat}

abbrev marker := marked Z

def Clear (N : Nat) :=
  ∀ x, N ≤ x → x ≤ max 953 (24*(N-1)+665) → 5 ∣ x → ¬ Z x

theorem Clear.all (q : Clear N) : ∀ x, N ≤ x → 5 ∣ x → ¬ Z x := by
  intro x hx d z
  obtain ⟨y,lo,hi,p,w⟩ := (Predecessor.window23 N).mp ⟨x,hx,d,z⟩
  exact q _ lo hi p w

theorem Clear.law (q : Clear N) : Sample.Law marker (70*(N+200)) := by
  have t := actual_tail N q.all
  refine ⟨by omega,?_,?_⟩
  · intro n hn z
    have c : Pulse.After.Clear N := fun x p => q.all x (by omega)
    have e : Pulse.After.Hit (10*n-1) := ⟨by omega,z⟩
    have f := (Pulse.After.next c (by omega) e).2
    unfold marker marked
    rw [show 10*(3*n)-1=3*(10*n-1)+2 by omega]
    exact f
  · intro n hn
    rw [← Nat.mul_assoc] at hn
    exact (t.marked_iff hn).mp

def read (N : Nat) := Sample.Seen marker (70*(N+200))

theorem Clear.read_eq (q : Clear N) : read N = labels Z (N+200) := by
  funext r
  exact propext (q.law.read (t := 210*(N+200)) (by omega) r)

theorem Clear.classify (q : Clear N) :
    Catalog (read N) (210*(N+200)) ∧ Models (read N) Z := by
  rw [q.read_eq]
  exact (actual_tail N q.all).classification

def cutoff (m : Nat) := 90*m
def passes (m : Nat) :=
  Clear (cutoff m) ∧ Sample.Fits marker (70*(cutoff m+200)) m

/-- The set read from this one interval is exactly the true catalogue
whenever a representation with the proposed label bound exists. -/
theorem read_all (h : Catalog S m) (p : Models S Z) :
    Clear (cutoff m) ∧ read (cutoff m) = S := by
  obtain ⟨r,L,e,last,_,b,_⟩ := Read.extrema (S := S) ⟨⟨m,h⟩,p⟩
  have a := h.bound _ e
  have q : Clear (cutoff m) := by
    intro x lo _ d
    unfold cutoff at lo
    exact last.2.2 _ (by omega) d
  exact ⟨q,q.classify.1.identify h q.classify.2 p⟩

theorem single_test (m : Nat) : (∃ S, Catalog S m ∧ Models S Z) ↔ passes m := by
  constructor
  · rintro ⟨S,h,p⟩
    obtain ⟨q,e⟩ := read_all h p
    exact ⟨q,fun r _ a => h.bound _ (by rw [← e]; exact a)⟩
  · rintro ⟨q,f⟩
    obtain ⟨c,p⟩ := q.classify
    exact ⟨_,⟨f.bound,c.primitive,c.apart⟩,p⟩

theorem pointwise_iff : Rank.Pointwise 2 3 ↔ ∀ m, ¬ passes m := by
  constructor
  · intro q m h
    obtain ⟨S,c,p⟩ := (single_test m).mpr h
    have u : Represents S actual := ⟨⟨m,c⟩,p⟩
    exact actual_iff.mpr ⟨S,u,actual_nonempty u,fun _ v =>
      (u.same_iff v).mp ⟨0,fun _ _ => Iff.rfl⟩⟩ q
  · intro q
    apply Classical.byContradiction
    intro fail
    obtain ⟨S,⟨⟨m,h⟩,p⟩,_⟩ := actual_iff.mp fail
    exact q m ((single_test m).mp ⟨S,h,p⟩)

end IMark.Long.SparseWaves.RayCode23.Short
