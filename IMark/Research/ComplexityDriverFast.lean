import IMark.Research.ComplexityDriverTest

/-!
# Cached evaluator for a fixed convergence delay

Precompute all required game values once per tested digit level.
The cache agrees extensionally with the mathematical recurrence.
-/

namespace IMark.Driven.Rules

variable (R : Rules) {b E c a n m L : Nat}

private def readTable (xs : Array Nat) (i : Nat) := xs[i]?.getD 0

private def table : Nat → Array Nat
  | 0 => #[]
  | n+1 =>
    let xs := table n
    xs.push (mex ((R.moves n).map (readTable xs)))

private theorem table_size (n : Nat) : (R.table n).size = n := by
  induction n <;> simp_all [table]

private theorem table_ok (h : m < n) : readTable (R.table n) m = R.value m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases he : m = n
    · subst m
      have eq : (R.moves n).map (readTable (R.table n)) = (R.moves n).map R.value :=
        List.map_congr_left fun _ hi => ih (R.smaller hi)
      rw [R.value_eq,← eq,table]
      simp only [readTable,Array.getElem?_push,table_size,↓reduceIte,Option.getD_some]
    · rw [← ih (by omega : m < n)]
      simp only [table,readTable,Array.getElem?_push,table_size,ite_eq_right he]

def memo (n : Nat) : Nat → Nat :=
  let xs := R.table n
  fun i => if i < n then readTable xs i else R.value i

theorem memo_eq (n : Nat) : R.memo n = R.value := by
  funext i
  by_cases h : i < n
  · exact (ite_eq_left h).trans (R.table_ok h)
  · exact ite_eq_right h

private def testsWith (f : Nat → Nat) (N c : Nat) : Bool :=
  let F := fun m => R.tick ((divisions R.D m).map f)
  decide (∀ a < N, ∀ x y : Fin R.memories, R.Valid a x → R.Valid a y →
    steps F (a+R.w) c x = steps F (a+R.w) c y)

private def closedWith (f : Nat → Nat) (b E c L : Nat) : Bool :=
  decide (∀ n < b*L, ∃ m < L, min m (2*c+1) = min n (2*c+1) ∧
    m%b^(E+1) = n%b^(E+1) ∧ ∀ j ≤ E, ∀ i ≤ c, f (m/b^j-i) = f (n/b^j-i))

private def runLevel (b E c L : Nat) : Bool × Bool :=
  let N := b*L+c+R.w
  let xs := R.table N
  let f := fun i => if i < N then readTable xs i else R.value i
  if R.testsWith f (b*L) c then (true,closedWith f b E c L) else (false,false)

private theorem level_eq (b E c L : Nat) :
    R.runLevel b E c L =
      if ∀ a < b*L, R.MergeAt c a then (true,decide (R.Closed b E c L))
      else (false,false) := by
  let f := R.memo (b*L+c+R.w)
  change (if R.testsWith f (b*L) c then (true,closedWith f b E c L) else (false,false)) = _
  unfold f
  rw [R.memo_eq]
  dsimp only [testsWith,closedWith]
  simp only [decide_eq_true_eq]
  rfl

private def fastSweep (b E c : Nat) : Nat → Nat → Bool
  | 0, L => (R.runLevel b E c L).2
  | k+1, L =>
    let t := R.runLevel b E c L
    t.1 && (t.2 || fastSweep b E c k (b*L))

private theorem fastSweep_eq (b E c k L : Nat) :
    R.fastSweep b E c k L = R.sweep b E c k L := by
  induction k generalizing L with
  | zero =>
    rw [fastSweep,sweep,level_eq]
    split
    · simp_all
    · rename_i h
      simp [h]
  | succ k ih =>
    rw [fastSweep,sweep,level_eq,ih]
    split <;> simp_all

/-- The fast version has the same stopping rule and verdict as checkBound. -/
def fastBound (b E c : Nat) : Bool :=
  decide (R.w ≤ c) && R.fastSweep b E c (R.historyCount b E c) (2*c+1)

theorem fastBound_iff (hb : 1 < b) (hd : R.Powers b E) (c : Nat) :
    R.fastBound b E c = true ↔ R.PaperBound c := by
  rw [fastBound,fastSweep_eq]
  exact R.checkBound_iff hb hd c

end IMark.Driven.Rules
