import IMark.Research.RayPointwiseSearch
import IMark.Research.ComplexityDriverComplete

/-!
# A convergence trichotomy for every finite i-Mark game with automatic inputs

The decision procedure assumes only that the true division lists are
produced by the supplied digit machine. It is not necessary to know an
automaton for higher values of the guesses. A second interface checks
a candidate for all actual values before returning either answer.
-/

namespace IMark.Driven

variable {b N M n L : Nat}

namespace Rules

variable (R : Rules)

theorem memories_pos : 0 < R.memories := Nat.pow_pos R.radix_pos

/-- An explicit linear upper bound on the endpoint of agreement. -/
def LinearWait (K : Nat) := ∀ a f g, R.Legal a f → R.Legal a g →
    ∀ m, K*(a+R.w) ≤ m+R.w → f m=g m

/-- One witness pair differing in every complete window inside
the first D guesses. -/
def Slow (a D : Nat) := ∃ f g, R.Legal a f ∧ R.Legal a g ∧
    ∀ m, a ≤ m → m+R.w ≤ a+D → ∃ i, i < R.w ∧ f (m+i) ≠ g (m+i)

theorem slow_of_nonreset (lo : R.w ≤ n) (bad : ¬ Reset R.update n L) :
    R.Slow n L := by
  obtain ⟨x,mismatch⟩ := Classical.not_forall.mp bad
  obtain ⟨y,diff⟩ := Classical.not_forall.mp mismatch
  let a := n-R.w
  have eq : a+R.w=n := Nat.sub_add_cancel lo
  obtain ⟨f,hf,bf,mf⟩ := R.realize a x
  obtain ⟨g,hg,bg,mg⟩ := R.realize a y
  have lf := R.restart hf
  have lg := R.restart hg
  rw [eq] at lf lg
  refine ⟨f,g,lf,lg,?_⟩
  intro m hm top
  apply Classical.byContradiction
  intro same
  let j := m-a-1
  have start : a+j+1=m := by have := R.positive;unfold j;omega
  have joined : steps R.update n (j+1) x = steps R.update n (j+1) y := by
    rw [← eq,R.steps_frame hf bf mf,R.steps_frame hg bg mg,start]
    exact R.encode_eq (fun i hi => Classical.byContradiction fun e => same ⟨i,hi,e⟩)
  apply diff
  rw [← Nat.add_sub_of_le (by omega : j+1 ≤ L),steps_add,steps_add R.update _ _ _ y,joined]

/-- A fixed ratio between the starting index and the length of the
slow interval, along one geometric progression. -/
def GeometricWait (b N : Nat) :=
  ∃ x i p, 0 < x ∧ 0 < p ∧ p ≤ N ∧
    ∀ t, 2*R.w ≤ b^(i+t*p) ∧ R.Slow (b^(i+t*p)*x) (b^(i+t*p))

end Rules

namespace Source

variable (A : Source b N) (R : Rules) (hb : 1 < b)

def point : Bool := (A.driver R).pointCheck R.memories_pos

def answers : Bool × Bool := (A.point R,A.check R)

theorem point_iff (read : A.Reads hb R.inputs) :
    A.point R = true ↔ R.Pointwise :=
  ((A.driver R).pointCheck_iff R.memories_pos hb (A.reads_update R hb read)).trans R.settles_iff

theorem answers_sound (read : A.Reads hb R.inputs) :
    ((A.answers R).1=true ↔ R.Pointwise) ∧
    ((A.answers R).2=true ↔ ∃ c, R.PaperBound c) :=
  ⟨A.point_iff R hb read,A.decides R hb read⟩

/-- The bound is given by the first meeting of the two scale tables. -/
theorem linear (read : A.Reads hb R.inputs) (yes : A.point R=true) :
    R.LinearWait ((A.driver R).factor R.memories_pos) := by
  intro a f g hf hg m late
  let T := A.driver R
  have pos := R.positive
  have scale : 1 < T.factor R.memories_pos := by
    have step := (T.meeting_spec R.memories_pos).1
    exact Nat.one_lt_pow (by omega) hb
  have wide := Nat.mul_le_mul_right (a+R.w) (show 2 ≤ T.factor R.memories_pos from scale)
  exact R.agreement hf hg
    (T.linear_wait R.memories_pos hb (A.reads_update R hb read) yes (by omega))
    (by change T.factor R.memories_pos*(a+R.w) ≤ m+R.w at late;omega)

theorem permanent (read : A.Reads hb R.inputs) (no : A.point R=false)
    (late : max R.w (b^((A.driver R).meeting R.memories_pos)) ≤ n) : R.Persistent n :=
  R.persistent_of_never (by omega) ((A.driver R).permanent R.memories_pos hb
    (A.reads_update R hb read) no (by omega))

theorem geometric (read : A.Reads hb R.inputs) (no : A.check R=false) :
    R.GeometricWait b N := by
  obtain ⟨_,x,i,p,hx,hp,up,all⟩ := A.failed R hb read no
  refine ⟨x,i+2*R.w*p,p,hx,hp,up,?_⟩
  intro t
  have wide := Nat.le_mul_of_pos_right (2*R.w) hp
  have big := Nat.lt_pow_self (n := i+2*R.w*p+t*p) hb
  have enough := Nat.le_mul_of_pos_right (b^(i+2*R.w*p+t*p)) hx
  refine ⟨by omega,R.slow_of_nonreset (by omega) ?_⟩
  have miss := all (2*R.w+t)
  rwa [Nat.add_mul,← Nat.add_assoc] at miss

/-- With automatic division inputs, the only intermediate behaviour is
a linear upper bound with a matching linear lower bound along a geometric
subsequence of starts. The other alternatives are disjoint from it. -/
theorem trichotomy (read : A.Reads hb R.inputs) :
    (∃ c, R.PaperBound c) ∨
    (R.Pointwise ∧ ¬ (∃ c, R.PaperBound c) ∧
      R.LinearWait ((A.driver R).factor R.memories_pos) ∧ R.GeometricWait b N) ∨
    (¬ R.Pointwise ∧ ∀ n, max R.w (b^((A.driver R).meeting R.memories_pos)) ≤ n →
      R.Persistent n) := by
  by_cases yes : A.check R=true
  · exact .inl ((A.decides R hb read).mp yes)
  by_cases point : A.point R=true
  · exact .inr (.inl ⟨(A.point_iff R hb read).mp point,mt (A.decides R hb read).mpr yes,
      A.linear R hb read point,A.geometric R hb read (Bool.eq_false_iff.mpr yes)⟩)
  exact .inr (.inr ⟨mt (A.point_iff R hb read).mpr point,
    fun _ => A.permanent R hb read (Bool.eq_false_iff.mpr point)⟩)

end Source

namespace Candidate

variable (C : Candidate b M) (hb : 1 < b) (R : Rules) {p w : Bool}

/-- Verification is for the complete true value word. Rejection gives
no game information. Accepted inputs give two conclusive answers. -/
def fullVerdict (L : Nat) : Option (Bool × Bool) :=
  if C.verify hb R L then some ((C.source hb R L).answers R) else none

theorem full_sound (ok : C.fullVerdict hb R L = some (p,w)) :
    (p=true ↔ R.Pointwise) ∧ (w=true ↔ ∃ c, R.PaperBound c) := by
  unfold fullVerdict at ok
  split at ok
  · rename_i valid
    have result := (C.source hb R L).answers_sound R hb (C.reads hb R valid)
    rwa [Option.some.inj ok] at result
  contradiction

theorem full_complete :
    (∃ L p w, C.fullVerdict hb R L = some (p,w)) ↔ C.Leading hb ∧ C.val hb=R.value := by
  rw [← C.certificate_iff hb R]
  constructor
  · rintro ⟨L,p,w,ok⟩
    unfold fullVerdict at ok
    split at ok
    · exact ⟨L,by assumption⟩
    contradiction
  rintro ⟨L,valid⟩
  exact ⟨L,_,_,by rw [fullVerdict,ite_eq_left valid]⟩

end Candidate
end IMark.Driven
