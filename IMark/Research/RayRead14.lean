import IMark.Research.RayMark14
import IMark.Research.RayLast14
import IMark.Research.RaySample

/-!
# A short linear test for every first-game catalogue up to a label bound

Read only central heaps in the predecessor interval and heaps 5*n-2
with n odd in one factor-three interval. The checks below use the
genuine recurrence. A new bound on the last central zero comes from
a permanent mark with small ternary order.
-/

namespace IMark.Long.SparseWaves.RayCode14.Read

open Sparse (LastFive)

variable {S : Nat → Prop} {m N n : Nat}

abbrev actual := value 1 4
abbrev Z (x : Nat) := actual x = 0
def marker (n : Nat) := ¬ 2 ∣ n ∧ event Z n

def Clear (N : Nat) :=
  ∀ x, N ≤ x → x ≤ max 669 (108*(N-1)+525) → 5 ∣ x → ¬ Z x

theorem Clear.all (q : Clear N) : ∀ x, N ≤ x → 5 ∣ x → ¬ Z x := by
  intro x hx d z
  obtain ⟨y,lo,hi,p,w⟩ := (Predecessor.window14 N).mp ⟨x,hx,d,z⟩
  exact q _ lo hi p w

theorem extrema (p : Represents S actual) :
    ∃ r L, S r ∧ LastFive 1 4 L ∧ (∀ t, S t → t ≤ r) ∧
      2*L < 45*r ∧ r ≤ 17*(L+201) := by
  obtain ⟨r,L,u,d,z,mx,last,_,bound⟩ := FirstEvent14.Drift.extrema p
  have h : LastFive 1 4 L :=
    ⟨d,z,fun x lo e v => Nat.not_lt_of_ge (last _ e v) lo⟩
  obtain ⟨s,w,t⟩ := FirstEvent14.Mark.large_label h p
  have := mx s w
  exact ⟨r,L,u,h,mx,by omega,bound⟩

theorem Clear.law (q : Clear N) : Sample.Law marker (6*(N+200)) := by
  have t := actual_tail N q.all
  have p : Represents (labels Z (N+200)) actual := ⟨⟨_,t.catalog⟩,t.classification.2⟩
  obtain ⟨_,L,_,last,_⟩ := extrema p
  have low : L < N := Nat.lt_of_not_ge (fun a => q.all _ a last.1 last.2.1)
  refine ⟨by omega,?_,?_⟩
  · rintro n hn ⟨d,z⟩
    have e : FirstEvent14.Mark.Hit (5*n-2) := ⟨by omega,z⟩
    have f := (e.next last (by omega)).2
    exact ⟨by omega,by unfold event; rw [show 5*(3*n)-2=3*(5*n-2)+4 by omega]; exact f⟩
  · rintro n hn ⟨d,z⟩
    rw [← Nat.mul_assoc] at hn
    have c : 17*(N+200) ≤ n := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 17 ≤ 3*6)) hn
    obtain ⟨a,b⟩ := t.descend (n := n) c z
    exact ⟨a,by omega,b⟩

def read (N : Nat) := Sample.Seen marker (6*(N+200))

theorem Clear.read_eq (q : Clear N) : read N = labels Z (N+200) := by
  have t := actual_tail N q.all
  funext r
  apply propext
  rw [read,q.law.read (t := 2600*(N+200)) (by omega)]
  constructor
  · rintro ⟨e,j,d,_,p⟩
    exact ⟨e,j,d,p⟩
  · rintro ⟨e,j,d,p⟩
    exact ⟨e,j,d,t.odd d p,p⟩

theorem Clear.classify (q : Clear N) :
    Catalog (read N) (17*(N+200)) ∧ Models (read N) Z := by
  rw [q.read_eq]
  exact (actual_tail N q.all).classification

def cutoff (m : Nat) := (45*m+1)/2
def passes (m : Nat) :=
  Clear (cutoff m) ∧ Sample.Fits marker (6*(cutoff m+200)) m

/-- The set read from this one interval is exactly the true catalogue
whenever a representation with the proposed label bound exists. -/
theorem read_all (h : Catalog S m) (p : Models S Z) :
    Clear (cutoff m) ∧ read (cutoff m) = S := by
  obtain ⟨r,L,e,last,_,b,_⟩ := extrema (S := S) ⟨⟨m,h⟩,p⟩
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
    exact ⟨_,⟨f.bound,c.primitive,c.odd⟩,p⟩

theorem pointwise_iff : Rank.Pointwise 1 4 ↔ ∀ m, ¬ passes m := by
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

end IMark.Long.SparseWaves.RayCode14.Read
