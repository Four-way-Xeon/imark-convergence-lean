import IMark.Research.ComplexityDriverRank
import IMark.Research.ComplexityGapGraph

/-!
# A constant-rank subtree inside a long nonsynchronizing block

Label each digit state by an endomorphism of a finite memory. A level
`k` block acts by the composition of all its labels in lexicographic
order. Along every path down the block tree, rank can only increase.
This bounds how long one can keep avoiding a full constant-rank subtree.
-/

namespace IMark.Driven

open Endo IMark.Gaps

/-- A most-significant-digit-first automaton with transformation outputs.
Only the initial and transition functions of `A` are used. -/
structure Driver (b N M : Nat) where
  A : Machine b N
  emit : Fin N → Endo M

namespace Driver

variable {b N M i j n d k H r : Nat} {x y z : Fin N} (T : Driver b N M)

def child (x : Fin N) (i : Nat) : Fin N :=
  if h : i < b then T.A.step x ⟨i,h⟩ else x

theorem child_walk (x : Fin N) (hi : i < b) : T.A.Walk 1 x (T.child x i) := by
  refine ⟨⟨i,hi⟩, ?_⟩
  rw [child, dite_eq_left hi]
  rfl

def block : Nat → Fin N → Endo M
  | 0 => T.emit
  | k+1 => fun x => chain (fun i => block k (T.child x i)) b

theorem rank_down (h : T.A.Walk d x y) (k : Nat) :
    rank (T.block (k+d) x) ≤ rank (T.block k y) := by
  induction d generalizing x with
  | zero => have e : x = y := h; rw [e]; exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨i, hi⟩ := h
    rw [Nat.add_succ, block]
    refine Nat.le_trans (chain_component _ i.isLt) ?_
    simp only [child, dite_eq_left i.isLt]
    exact ih hi

theorem reachable_down (h : T.A.Reachable x) (w : T.A.Walk d x y) :
    T.A.Reachable y := by
  obtain ⟨i,hi,n,hw⟩ := h
  exact ⟨i,hi,n+d,T.A.join hw w⟩

/-- Every node in a subtree of height H has rank r. The leaves of the
subtree are themselves blocks at level k of the original tree. -/
def Flat (k r H : Nat) (x : Fin N) : Prop :=
  ∀ d j, d+j = H → ∀ y, T.A.Walk d x y → rank (T.block (k+j) y) = r

theorem flat_down (h : T.Flat k r H x) (w : T.A.Walk d x y) (e : d+j = H) :
    T.Flat k r j y :=
  fun a m ha z g => h (d+a) m (by omega) z (T.A.join w g)

/-- Whenever `t` more strict increases would exceed the memory size,
`t*H` levels suffice to find a full constant-rank tree of height H. -/
theorem flat_exists (t H : Nat) (hx : T.A.Reachable x)
    (high : t*H ≤ n) (near : M < rank (T.block n x) + t) :
    ∃ k r y, T.A.Reachable y ∧ rank (T.block n x) ≤ r ∧ T.Flat k r H y := by
  induction t generalizing x n with
  | zero =>
    have := rank_le (T.block n x)
    omega
  | succ t ih =>
    rw [Nat.succ_mul] at high
    by_cases h : T.Flat (n-H) (rank (T.block n x)) H x
    · exact ⟨_,_,_,hx,Nat.le_refl _,h⟩
    unfold Flat at h
    simp only [Classical.not_forall] at h
    obtain ⟨d,j,he,y,w,hn⟩ := h
    have inc := T.rank_down w (n-H+j)
    rw [show n-H+j+d = n by omega] at inc
    obtain ⟨k,r,z,hz,h₁,h₂⟩ := ih (T.reachable_down hx w) (by omega : t*H ≤ n-H+j)
      (by omega)
    exact ⟨k,r,z,hz,Nat.le_trans inc h₁,h₂⟩

/-- Repeatedly follow the leftmost or the rightmost child. -/
def edge (i : Nat) : Nat → Fin N → Fin N
  | 0 => id
  | j+1 => fun x => edge i j (T.child x i)

theorem edge_add (i j n : Nat) (x : Fin N) :
    T.edge i (j+n) x = T.edge i n (T.edge i j x) := by
  induction j generalizing x with
  | zero => simp [edge]
  | succ j ih => rw [Nat.succ_add]; exact ih (T.child x i)

/-- The first and last leaf control the two boundary invariants. -/
def Boundary (k r j : Nat) (x : Fin N) : Prop :=
  rank (T.block (k+j) x) = r ∧
  SameKer (T.block (k+j) x) (T.block k (T.edge 0 j x)) ∧
  SameImg (T.block (k+j) x) (T.block k (T.edge (b-1) j x))

theorem boundary_step (hb : 0 < b) (h : rank (T.block (k+(j+1)) x) = r)
    (hc : ∀ i < b, T.Boundary k r j (T.child x i)) :
    T.Boundary k r (j+1) x := by
  refine ⟨h,?_⟩
  have l := hc 0 hb
  have u := hc (b-1) (by omega)
  let F := fun i => T.block (k+j) (T.child x i)
  have e : T.block (k+(j+1)) x = chain F (b-1+1) := by
    rw [Nat.add_succ, block, Nat.sub_add_cancel hb]
  rw [e] at h ⊢
  exact ⟨fun a c => Iff.trans (chain_ker (h.trans l.1.symm) a c) (l.2.1 a c),
    fun a => Iff.trans (chain_img (h.trans u.1.symm) a) (u.2.2 a)⟩

theorem flat_boundary (hb : 0 < b) (h : T.Flat k r j x) :
    T.Boundary k r j x := by
  induction j generalizing x with
  | zero =>
    exact ⟨h 0 0 rfl x rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  | succ j ih =>
    apply T.boundary_step hb (h 0 (j+1) (by omega) x rfl)
    intro i hi
    exact ih (T.flat_down h (T.child_walk x hi) (by omega))

/-- Compatibility across one digit boundary is a question about a pair
of deterministic paths, one going right and the other going left. -/
def Fits (k j : Nat) (x : Fin N) (i : Nat) : Prop :=
  Compatible (T.block k (T.edge (b-1) j (T.child x i)))
    (T.block k (T.edge 0 j (T.child x (i+1))))

theorem boundary_iff (hb : 0 < b) (hc : ∀ i < b, T.Boundary k r j (T.child x i)) :
    T.Boundary k r (j+1) x ↔ ∀ i, i+1 < b → T.Fits k j x i := by
  let F := fun i => T.block (k+j) (T.child x i)
  have hr : ∀ i ≤ b-1, rank (F i) = r := fun i hi => (hc i (by omega)).1
  have e : T.block (k+(j+1)) x = chain F (b-1+1) := by
    rw [Nat.add_succ, block, Nat.sub_add_cancel hb]
  constructor
  · intro h i hi
    have eq := h.1
    rw [e] at eq
    exact transfer ((chain_iff hr).mp eq i (by omega)) (hc i (by omega)).2.2
      (hc (i+1) hi).2.1
  · intro h
    refine T.boundary_step hb ?_ hc
    rw [e]
    apply (chain_iff hr).mpr
    intro i hi
    exact transfer (h i (by omega)) (fun z => ((hc i (by omega)).2.2 z).symm)
      (fun a c => ((hc (i+1) (by omega)).2.1 a c).symm)

end Driver

end IMark.Driven
