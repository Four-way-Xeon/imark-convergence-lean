import IMark.Research.ComplexityDriverPump
import IMark.Research.ComplexityGap

/-!
# Executable synchronization test for automatic transformation streams

No long word is materialized. Each level updates an N by M table using
the b digit successors in order, where N counts digit automaton states
and M counts memory states. The cutoff is polynomial in these two
sizes. Memory itself can be exponential in a game's subtraction width.
-/

namespace IMark.Driven

open Endo IMark.Gaps

variable {b N M n t k i x : Nat}

/-- Apply the t successive updates starting at the absolute index n. -/
def steps (F : Nat → Endo M) (n : Nat) : Nat → Endo M
  | 0 => id
  | t+1 => F (n+t) ∘ steps F n t

theorem steps_add (F : Nat → Endo M) (n t u : Nat) (x : Fin M) :
    steps F n (t+u) x = steps F (n+t) u (steps F n t x) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change F (n+(t+u)) (steps F n (t+u) x) = F (n+t+u) (steps F (n+t) u (steps F n t x))
    rw [ih, Nat.add_assoc]

/-- All entering memories finish in the same state after the window. -/
def Reset (F : Nat → Endo M) (n t : Nat) : Prop :=
  ∀ x y, steps F n t x = steps F n t y

/-- Every sufficiently long window starting at a positive index resets. -/
def Uniform (F : Nat → Endo M) : Prop :=
  ∃ L, ∀ n, 0 < n → Reset F n L

theorem reset_inside {F : Nat → Endo M} {s u : Nat}
    (h : Reset F s u) (lo : n ≤ s) (hi : s+u ≤ n+t) : Reset F n t := by
  intro x y
  rw [show t = (s-n+u)+(n+t-(s+u)) by omega, steps_add, steps_add F n _ _ y,
    steps_add F n (s-n) u, steps_add F n (s-n) u, Nat.add_sub_of_le lo, h _ (steps F n (s-n) y)]

/-- Locate a whole positive aligned interval inside a window twice as long. -/
theorem aligned {P : Nat} (hp : 0 < P) (n : Nat) :
    ∃ z, 0 < z ∧ n ≤ P*z ∧ P*z+P ≤ n+2*P := by
  refine ⟨n/P+1, Nat.succ_pos _, ?_⟩
  have ha := Nat.div_add_mod n P
  have hm := Nat.mod_lt n hp
  rw [Nat.mul_succ]
  omega

namespace Driver

variable (T : Driver b N M) {F : Nat → Endo M}

/-- The advertised digit labels agree with the actual update stream on
every positive index. -/
def Reads (hb : 1 < b) (F : Nat → Endo M) : Prop :=
  ∀ n, 0 < n → F n = T.emit (T.A.run hb n)

theorem meaning (hb : 1 < b) (h : T.Reads hb F) (hx : 0 < x) (k : Nat) :
    T.block k (T.A.run hb x) = steps F (b^k*x) (b^k) := by
  induction k generalizing x with
  | zero => simp [block, steps, h x hx]
  | succ k ih =>
    let G := fun i => T.block k (T.child (T.A.run hb x) i)
    have aux (j : Nat) (hj : j ≤ b) :
        chain G j = steps F (b^(k+1)*x) (b^k*j) := by
      induction j with
      | zero => simp [chain, steps]
      | succ j hi =>
        let d : Fin b := ⟨j,hj⟩
        have hd : G j = steps F (b^(k+1)*x+b^k*j) (b^k) := by
          have hp : 0 < b*x := Nat.mul_pos (by omega) hx
          have e := ih (x := b*x+d.val) (by omega)
          rw [T.A.advance hb hx d, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ] at e
          simp only [G,child,dite_eq_left (show j < b by omega)]
          exact e
        funext a
        rw [chain, hi (by omega), hd, Nat.mul_succ, steps_add]
        rfl
    rw [block]
    simpa only [Nat.pow_succ] using aux b (Nat.le_refl b)

/-- One row for each digit state, one column for each incoming memory. -/
abbrev Table (N M : Nat) := Vector (Vector (Fin M) M) N

def base : Table N M := Vector.ofFn fun q => Vector.ofFn (T.emit q)

def bump (prev : Table N M) : Table N M :=
  Vector.ofFn fun q =>
    Vector.ofFn (chain (fun i a => prev[(T.child q i).val][a.val]) b)

def table (k : Nat) : Table N M := Nat.repeat T.bump k T.base

theorem table_correct (k : Nat) (q : Fin N) (a : Fin M) :
    (T.table k)[q.val][a.val] = T.block k q a := by
  induction k generalizing q a with
  | zero => simp [table, Nat.repeat, base, block]
  | succ k ih =>
    change (T.bump (T.table k))[q.val][a.val] = _
    simp only [bump, Vector.getElem_ofFn, ih, block]

def same (row : Vector (Fin M) M) : Bool :=
  if hp : 0 < M then (List.finRange M).all fun a => row[a.val] == row[0] else true

theorem same_iff (row : Vector (Fin M) M) :
    same row = true ↔ ∀ a c : Fin M, row[a.val] = row[c.val] := by
  unfold same
  split
  · rename_i hp
    simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
    exact ⟨fun h a c => (h a).trans (h c).symm, fun h a => h a ⟨0,hp⟩⟩
  · exact iff_of_true rfl fun a _ => by omega

/-- Test all reachable rows of a given transformation table. -/
def good (tab : Table N M) : Bool :=
  let flags := Vector.ofFn fun q => same tab[q.val]
  let ok := T.A.checkReach flags N
  (List.finRange b).all fun d => d.val == 0 || ok[(T.A.first d).val]

def checkAt (k : Nat) : Bool := T.good (T.table k)

/-- A total decision procedure, with no externally supplied search limit. -/
def check : Bool := T.checkAt (cutoff N M)

theorem checkAt_iff (k : Nat) :
    T.checkAt k = true ↔ ∀ q, T.A.Reachable q → rank (T.block k q) ≤ 1 := by
  unfold checkAt good
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq, Machine.reach_iff, Vector.getElem_ofFn, same_iff, table_correct, rank_one]
  constructor
  · rintro h q ⟨d,hd,n,hw⟩
    obtain ⟨m,_,hm,_,hw'⟩ := T.A.shorten hw (by decide : 0 < 1)
    exact (h d).resolve_left (by omega) m (by omega) q hw'
  · intro h d
    by_cases he : d.val = 0
    · exact Or.inl he
    · exact Or.inr (fun n _ q w => h q ⟨d,by omega,n,w⟩)

/-- Any successful level, including one before the worst-case cutoff,
supplies a valid window length. -/
theorem bound (hb : 1 < b) (h : T.Reads hb F) (hc : T.checkAt k = true)
    (n : Nat) : Reset F n (2*b^k) := by
  obtain ⟨z,hz,lo,hi⟩ := aligned (P := b^k) (Nat.pow_pos (by omega)) n
  have hr := (T.checkAt_iff k).mp hc _ (T.A.reachable hb hz)
  rw [T.meaning hb h hz] at hr
  exact reset_inside ((rank_one _).mp hr) lo hi

theorem failure (hb : 1 < b) (h : T.Reads hb F) (hc : T.check = false) :
    ∃ x i p, 0 < x ∧ 0 < p ∧ p ≤ N ∧
      ∀ t, ¬ Reset F (b^(i+t*p)*x) (b^(i+t*p)) := by
  have hn : ¬ T.checkAt (cutoff N M) = true := by rw [← check, hc]; decide
  rw [T.checkAt_iff] at hn
  simp only [Classical.not_forall] at hn
  obtain ⟨q,hq,hn⟩ := hn
  obtain ⟨y,i,p,hy,hp,hle,hw⟩ := T.fails_forever (by omega) hq (by omega)
  obtain ⟨x,hx,rfl⟩ := T.A.prefix_of_reachable hb hy
  refine ⟨x,i,p,hx,hp,hle,?_⟩
  intro t hr
  have hgt := hw t
  rw [T.meaning hb h hx] at hgt
  exact Nat.not_le_of_lt hgt ((rank_one _).mpr hr)

theorem decides (hb : 1 < b) (h : T.Reads hb F) :
    T.check = true ↔ Uniform F := by
  constructor
  · intro hc
    exact ⟨_,fun n _ => T.bound hb h hc n⟩
  · rintro ⟨L,hL⟩
    apply Classical.byContradiction
    intro hn
    have hc : T.check = false := Bool.eq_false_iff.mpr hn
    obtain ⟨x,i,p,hx,hp,_,hw⟩ := T.failure hb h hc
    have hh := Nat.lt_pow_self (n := i+L*p) hb
    have hl := Nat.le_mul_of_pos_right L hp
    apply hw L
    exact reset_inside (hL _ (Nat.mul_pos (Nat.pow_pos (by omega)) hx))
      (Nat.le_refl _) (by omega)

/-- A repeated table is a shortcut for negative certificates. The cutoff
theorem remains independent of finding a short period. -/
theorem loop {j p : Nat} (he : T.table (j+p) = T.table j) (t : Nat) :
    T.table (j+t*p) = T.table j := by
  have shift (a c : Nat) (h : T.table a = T.table c) (i : Nat) :
      T.table (a+i) = T.table (c+i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact congrArg T.bump ih
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,shift _ _ ih p,he]

theorem rejects_cycle {j p : Nat} (hb : 1 < b) (h : T.Reads hb F) (hp : 0 < p)
    (hc : T.checkAt j = false) (he : T.table (j+p) = T.table j) : ¬ Uniform F := by
  rintro ⟨L,hL⟩
  have hk : T.checkAt (j+L*p) = true := by
    apply (T.checkAt_iff _).mpr
    intro q hq
    obtain ⟨x,hx,rfl⟩ := T.A.prefix_of_reachable hb hq
    rw [T.meaning hb h hx,rank_one]
    have hh := Nat.lt_pow_self (n := j+L*p) hb
    have hl := Nat.le_mul_of_pos_right L hp
    exact reset_inside (hL _ (Nat.mul_pos (Nat.pow_pos (by omega)) hx))
      (Nat.le_refl _) (show b^(j+L*p)*x + L ≤ b^(j+L*p)*x+b^(j+L*p) by omega)
  unfold checkAt at hk hc
  rw [T.loop he L,hc] at hk
  contradiction

end Driver

end IMark.Driven
