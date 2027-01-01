import IMark.Research.WaitFast

/-!
# A leading power of two with one exceptional input

For x > 0 let f(x) retain only the highest nonzero binary digit of x.
Set f(0)=3. A five-state reader recognizes the entire graph, including
arbitrary common leading zeroes. The exceptional value changes only
the global upper constant. The sharp lower constant is negative.
-/

namespace IMark.Driven.Joint.Slope.Example

def f (n : Nat) : Nat :=
  if n=0 then 3 else if n=1 then 1 else 2*f (n/2)
termination_by n
decreasing_by omega

inductive State where
  | start | one | spike | high | dead
  deriving DecidableEq

open State

def step : State → Letter 2 → State
  | start,d =>
    if d.1.val=0 then (if d.2.val=0 then start else one)
    else if d.2.val=1 then high else dead
  | one,d => if d.1.val=0 ∧ d.2.val=1 then spike else dead
  | high,d => if d.2.val=0 then high else dead
  | spike,_ | dead,_ => dead

def machine : Reader 2 State where
  initial := start
  step := step
  accept q := decide (q=high ∨ q=spike)
  states := [start,one,spike,high,dead]
  complete := by intro q; cases q <;> simp

def phase (x y : Nat) : State :=
  if x=0 then
    if y=0 then start else if y=1 then one else if y=3 then spike else dead
  else if f x=y then high else dead

private theorem advance_zero (y : Nat) (d : Letter 2) :
    step (phase 0 y) d = phase d.1.val (2*y+d.2.val) := by
  have x := d.1.isLt
  have z := d.2.isLt
  have digit : f d.1.val = if d.1.val=0 then 3 else 1 := by
    rw [f]
    split
    · rfl
    rw [ite_eq_left (by omega : d.1.val=1)]
  rcases (show y=0 ∨ y=1 ∨ y=3 ∨ (y≠0 ∧ y≠1 ∧ y≠3) by omega) with
    rfl|rfl|rfl|⟨h0,h1,h3⟩
  all_goals simp [phase,step, *]
  all_goals repeat' first | rfl | contradiction | omega | split

theorem advance (x y : Nat) (d : Letter 2) :
    step (phase x y) d = phase (2*x+d.1.val) (2*y+d.2.val) := by
  have digit := d.1.isLt
  have low := d.2.isLt
  by_cases hz : x=0
  · simpa [hz] using advance_zero y d
  have next : 2*x+d.1.val ≠ 0 := by omega
  have eq : f (2*x+d.1.val) = 2*f x := by
    rw [f,ite_eq_right next,ite_eq_right (by omega),show (2*x+d.1.val)/2=x by omega]
  simp only [phase,ite_eq_right hz,ite_eq_right next,eq]
  split <;> simp only [step] <;> repeat' first | rfl | omega | split

theorem run (w : List (Letter 2)) :
    machine.run machine.initial w = phase (fst w) (snd w) := by
  rcases List.eq_nil_or_concat w with e|⟨u,d,e⟩
  · rw [e]
    rfl
  rw [List.concat_eq_append] at e
  rw [e,machine.run_append,run u,fst_digit,snd_digit]
  exact advance _ _ _
termination_by w.length
decreasing_by rw [e];simp

theorem reads : machine.Reads (fun a c => f a=c) := by
  intro w
  rw [run]
  by_cases z : fst w=0
  · have f0 : f 0=3 := by rw [f];rfl
    simp only [machine,phase,z,ite_true,f0,decide_eq_true_eq]
    repeat' first | omega | split | simp_all
  simp only [machine,phase,ite_eq_right z,decide_eq_true_eq]
  split <;> simp_all

set_option maxHeartbeats 4000000 in
theorem fast_rates : fast machine false=(1,2) ∧ fast machine true=(1,1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem fast_heights :
    fastConstants machine false=⟨-1,-1,65536⟩ ∧
    fastConstants machine true=⟨3,0,65536⟩ := by
  decide +kernel

/-- All integer starts are covered by the correctness theorem for
the reader and the exact evaluations above. -/
theorem certified :
    Height.Maxima.Valid ⟨-1,-1,65536⟩ f (edge false (1,2)) ∧
    Height.Maxima.Valid ⟨3,0,65536⟩ f (edge true (1,1)) := by
  have lo := (fast_exact machine (by decide) reads false).1
  have hi := (fast_exact machine (by decide) reads true).1
  rw [fast_heights.1,fast_rates.1] at lo
  rw [fast_heights.2,fast_rates.2] at hi
  exact ⟨lo,hi⟩

/-- Independent closed form, useful for comparing the output against
the known endpoint values and checking early inputs. -/
theorem block {k a : Nat} (lo : 2^k ≤ a) (hi : a < 2^(k+1)) : f a=2^k := by
  induction k generalizing a with
  | zero =>
    have e : a=1 := by rw [Nat.pow_zero] at lo; rw [Nat.pow_one] at hi;omega
    rw [e,f]
    rfl
  | succ k ih =>
    have pos := Nat.pow_pos (n:=k) (by decide : 0<2)
    rw [Nat.pow_succ] at lo
    rw [Nat.pow_succ] at hi
    rw [f,ite_eq_right (by omega),ite_eq_right (by omega),
      ih (a:=a/2) (by omega) (by omega),Nat.pow_succ,Nat.mul_comm]

theorem exact_hits (k : Nat) : f (2^k)=2^k ∧ f (2^(k+1)-1)=2^k := by
  have pos := Nat.pow_pos (n:=k) (by decide : 0<2)
  have more : 2^k < 2^(k+1) := by rw [Nat.pow_succ];omega
  exact ⟨block (Nat.le_refl _) more,block (by omega) (by omega)⟩

/-- For this example the generic cutoff of 65536 can be sharpened
to 1, and the upper estimate fails at 0. -/
theorem exact_start : 0 < f 0 ∧ ∀ a, 0 < a → f a ≤ a ∧ a < 2*f a := by
  refine ⟨by rw [f];decide,?_⟩
  intro a ha
  have lo := Nat.log2_self_le (by omega : a ≠ 0)
  have hi := Nat.lt_log2_self (n:=a)
  rw [block lo hi]
  rw [Nat.pow_succ] at hi
  omega

end IMark.Driven.Joint.Slope.Example
