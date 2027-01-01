import IMark.Research.PulseRuns

/-!
# Local deadlines triggered by a monochromatic run

T is the heap of the first sampled outcome. The next c updates
are at T through T+c−1, leaving a window starting at T+c−v.
The binary outcome of every prediction must then match truth.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

def start (n : Nat) := 6*n+5

/-- No restriction on the entering history. -/
def Deadline (u len : Nat) (loss : Bool) (c : Nat) : Prop :=
  ∀ n, Run u n len loss →
    ∀ a f, Follows u (5-u) a f → a+(5-u) ≤ start n →
    ∀ m, start n+c ≤ m+(5-u) → (f m=0 ↔ value u (5-u) m=0)

/-- A lower bound will use two ordinary legal initial windows. -/
def Delay (u len : Nat) (loss : Bool) (c : Nat) : Prop :=
  ∃ n, Run u n len loss ∧ ∃ a f g,
    a+(5-u)=start n ∧ Legal u (5-u) a f ∧ Legal u (5-u) a g ∧
    ¬ (f (a+c-1)=0 ↔ g (a+c-1)=0)

structure Case where
  u : Nat
  len : Nat
  loss : Bool
  c : Nat
  d : Nat
  r : Nat

namespace Case

def v (s : Case) := 5-s.u
def base (s : Case) := 6*(s.d*4+s.r)+5
def slope (s : Case) := 6*s.d
def index (s : Case) (k : Nat) := s.d*(k+4)+s.r
def top (s : Case) (k x : Nat) := s.slope*k+x
def last (s : Case) := s.base+s.c-s.v

def Valid (s : Case) :=
  (s.u=1 ∨ s.u=2) ∧ 0<s.d ∧ s.r<s.d ∧ s.v≤s.c ∧ s.base+s.c<10000

instance (s : Case) : Decidable s.Valid := by unfold Valid;infer_instance

variable (s : Case) {k m i j : Nat}

theorem pos (h : s.Valid) : 0<s.slope := by
  unfold Valid at h
  unfold slope
  omega

theorem origin (k : Nat) : s.top k s.base = start (s.index k) := by
  unfold top base start slope index
  rw [Nat.mul_add s.d k 4,Nat.mul_add 6 (_+_) _,Nat.mul_add 6 (s.d*k),
    Nat.mul_add 6 (s.d*4),Nat.mul_assoc 6 s.d k]
  omega

theorem sub (k : Nat) (h : j≤i) : s.top k i-j=s.top k (i-j) := by
  unfold top;omega

theorem double (_hi : 2 ∣ i) : s.top k i / 2 = (s.slope/2)*k+i/2 := by
  have h : s.slope/2=3*s.d := by unfold slope;omega
  rw [h,show s.top k i=2*(3*s.d*k)+i by
    unfold top slope;rw [← Nat.mul_assoc 2,← Nat.mul_assoc 2],Nat.mul_add_div (by decide)]

theorem triple (_hi : 3 ∣ i) : s.top k i / 3 = (s.slope/3)*k+i/3 := by
  have h : s.slope/3=2*s.d := by unfold slope;omega
  rw [h,show s.top k i=3*(2*s.d*k)+i by
    unfold top slope;rw [← Nat.mul_assoc 3,← Nat.mul_assoc 3],Nat.mul_add_div (by decide)]

def Mismatch (s : Case) (k : Nat) (f : Nat → Nat) (i : Nat) :=
  ¬ (f (s.top k i)=0 ↔ value s.u s.v (s.top k i)=0)

def Bad (s : Case) (k : Nat) :=
  ∃ a f, Follows s.u s.v a f ∧ a+s.v≤s.top k s.base ∧
    ∃ j, j<s.v ∧ s.Mismatch k f (s.last+j)

def Pass (s : Case) := ∀ k, Run s.u (s.index k) s.len s.loss → ¬s.Bad k

theorem forever (valid : s.Valid) (safe : s.Pass)
    (run : Run s.u (s.index k) s.len s.loss) {a : Nat} {f : Nat → Nat}
    (hf : Follows s.u s.v a f) (ready : a+s.v≤start (s.index k))
    (late : start (s.index k)+s.c ≤ m+s.v) :
    f m=0 ↔ value s.u s.v m=0 := by
  rw [← s.origin] at ready late
  have steps : 0<s.u ∧ s.u<s.v := by
    have := valid.1
    unfold v;omega
  have le := valid.2.2.2.1
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases old : m<s.top k s.base+s.c
    · apply Classical.byContradiction
      intro e
      have h : s.top k s.last ≤ m := by unfold top last at *;omega
      apply safe k run
      refine ⟨a,f,hf,ready,m-s.top k s.last,?_,?_⟩
      · unfold top last at *;omega
      unfold Mismatch
      rw [show s.top k (s.last+(m-s.top k s.last))=m by unfold top at *;omega]
      exact e
    rw [Tracks.zero_iff hf (by omega),Tracks.real_zero_iff steps.1 steps.2 (by omega)]
    exact and_congr (not_congr (ih _ (by omega) (by omega)))
      (and_congr (not_congr (ih _ (by omega) (by omega))) Iff.rfl)

end Case

end IMark.Long.Pulse.Sixth.Merge
