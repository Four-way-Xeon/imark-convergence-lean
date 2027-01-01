import IMark.Research.WaitSync

/-!
# Evaluating the readers without enumerating the state space

Only the current transformation tables are materialized. Each new
input digit uses the previous tables, so evaluating a late interval
does not recursively expand every heap in that interval. The compiled
tests take two natural numbers and require no search horizon.
-/

namespace IMark.Driven.Joint

variable {b N M w : Nat}

namespace Cache

abbrev Map (M : Nat) := Vector (Fin M) M
abbrev Row (M : Nat) := Map M × Map M × Map M × Map M
abbrev State (N M w : Nat) := Fin (w+2) × Fin (w+2) × Row M × Vector (Row M) N

def saveRow (r : Blocks.Row M) : Row M :=
  (Vector.ofFn r.whole, Vector.ofFn r.head, Vector.ofFn r.tail, Vector.ofFn r.middle)

def applyMap (v : Map M) : Endo M := fun x => v[x.val]

def loadRow (v : Row M) : Blocks.Row M :=
  (applyMap v.1, applyMap v.2.1, applyMap v.2.2.1, applyMap v.2.2.2)

theorem load_save_row (r : Blocks.Row M) : loadRow (saveRow r) = r := by
  have back (f : Endo M) : applyMap (Vector.ofFn f) = f := by
    funext x
    simp [applyMap]
  simp only [loadRow,saveRow,back]
  rfl

def save (q : Carry.State N M w) : State N M w :=
  (q.1, q.2.1, saveRow (q.2.2 none), Vector.ofFn fun i => saveRow (q.2.2 (some i)))

def load (v : State N M w) : Carry.State N M w :=
  (v.1, v.2.1, fun
    | none => loadRow v.2.2.1
    | some i => loadRow v.2.2.2[i.val])

theorem load_save (q : Carry.State N M w) : load (save q) = q := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  cases i <;> simp [load,save,load_save_row]

variable (T : Driver b N M) (hb : 1 < b)

def step (d : Letter b) (q : State N M w) : State N M w :=
  save (Carry.step T hb d (load q))

theorem fold (ds : List (Letter b)) (q : Carry.State N M w) :
    load (ds.foldr (step T hb) (save q)) = ds.foldr (Carry.step T hb) q := by
  induction ds with
  | nil => exact load_save q
  | cons d ds ih =>
    rw [List.foldr_cons,List.foldr_cons,step,load_save,ih]

include hb in
private theorem shrink {a c : Nat} (ne : ¬ (a = 0 ∧ c = 0)) : a/b + c/b < a+c := by
  by_cases z : a = 0
  · have := Nat.div_lt_self (show 0 < c by omega) hb
    have := Nat.div_le_self a b
    omega
  have := Nat.div_lt_self (show 0 < a by omega) hb
  have := Nat.div_le_self c b
  omega

/-- Simultaneous digits in the order used by the interval algorithm. -/
def lowDigits (a c : Nat) : List (Letter b) :=
  if h : a = 0 ∧ c = 0 then []
  else (⟨a%b,Nat.mod_lt _ (by omega)⟩,⟨c%b,Nat.mod_lt _ (by omega)⟩) ::
    lowDigits (a/b) (c/b)
termination_by a+c
decreasing_by apply shrink hb; omega

theorem lowDigits_spec (a c : Nat) :
    fst (lowDigits hb a c).reverse = a ∧ snd (lowDigits hb a c).reverse = c := by
  rw [lowDigits]
  split
  · next h => simp [h.1,h.2,fst,snd,number]
  next h =>
    obtain ⟨left,right⟩ := lowDigits_spec (a/b) (c/b)
    rw [List.reverse_cons,fst_digit,snd_digit,left,right]
    exact ⟨Nat.div_add_mod a b,Nat.div_add_mod c b⟩
termination_by a+c
decreasing_by apply shrink hb; omega

variable (A : Source b N) (R : Rules)

/-- The same transition map as in the formal reader. Its two relevant
evaluations use a bounded table for each low-digit pass. -/
def summary (a c : Nat) : Sync.State R N :=
  let ds := lowDigits hb a c
  (Bounds.describe R a c, fun x =>
    load (ds.foldl (fun q d => step (A.driver R) hb d q) (save x)))

theorem summary_eq (a c : Nat) :
    summary hb A R a c = Sync.summary A R hb (lowDigits hb a c).reverse := by
  obtain ⟨left,right⟩ := lowDigits_spec hb a c
  unfold summary Sync.summary
  rw [left,right]
  refine Prod.ext rfl ?_
  funext x
  have e := fold (A.driver R) hb (lowDigits hb a c).reverse (w := R.w) x
  rw [List.foldr_reverse] at e
  exact e

end Cache

variable (A : Source b N) (R : Rules) (hb : 1 < b)

/-- Test a proposed deadline at a concrete start. -/
def checkWait (a c : Nat) : Bool :=
  Sync.test A R hb (Cache.summary hb A R a c) 0

/-- Test a proposed least finite deadline at a concrete start. -/
def checkLeast (a c : Nat) : Bool :=
  Sync.earliest A R hb (Cache.summary hb A R a c)

theorem checkWait_iff (read : A.Reads hb R.inputs) (a c : Nat) :
    checkWait A R hb a c = true ↔ R.Waits a c := by
  obtain ⟨left,right⟩ := Cache.lowDigits_spec hb a c
  rw [checkWait,Cache.summary_eq,Sync.test_summary A R hb read,left,right]
  rfl

theorem checkLeast_iff (read : A.Reads hb R.inputs) (a c : Nat) :
    checkLeast A R hb a c = true ↔ R.LeastWait a c := by
  obtain ⟨left,right⟩ := Cache.lowDigits_spec hb a c
  rw [checkLeast,Cache.summary_eq,Sync.earliest_summary A R hb read,left,right]

end IMark.Driven.Joint
