import Std

/-!
# A finite graph test for bounded gaps in automatic sets

Background: Cobham's gap theorem, and Rigo–Waxweiler, arXiv:0907.0624,
Lemmas 4, 6 and 7. Here the graph argument gives an explicit cutoff
`N²+N` for the length of an accepting suffix in an `N`-state machine.

A walk to a final state can be shortened while preserving its length
modulo any positive period `p`, to a walk of length below `N*p`.
Starting from any state, the first `N` transitions on zero also visit
a cycle of length at most `N`. Together these facts supply the cutoff
without a search through all subsets of states.
-/

namespace IMark.Gaps

/-- A digit automaton with a distinguished table for the first digit.
Only the entries for nonzero first digits participate in the test. -/
structure Machine (b N : Nat) where
  first : Fin b → Fin N
  step : Fin N → Fin b → Fin N
  final : Fin N → Bool

/-- Number of transitions tested after a positive prefix. -/
def cutoff (N : Nat) : Nat := N*N+N

variable {b N : Nat}

theorem collision (f : Nat → Fin N) :
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  let xs := (List.range (N+1)).map fun i => (f i).val
  have nd : xs.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j _ hj hij
    simp only [xs, List.getElem_map, List.getElem_range]
    simp only [xs, List.length_map, List.length_range] at hj
    exact fun e => h ⟨i, j, hij, by omega, Fin.ext e⟩
  have sub : xs ⊆ List.range N := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (f i).isLt
  have hn := nd.length_le_of_subset sub
  simp [xs] at hn
  omega

namespace Machine

variable (A : Machine b N) {n m p i j : Nat} {x y z : Fin N}

/-- A path labeled by a word of exactly the indicated length. -/
def Walk : Nat → Fin N → Fin N → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ d, Walk n (A.step x d) y

theorem join (h : A.Walk n x y) (g : A.Walk m y z) : A.Walk (n+m) x z := by
  induction n generalizing x with
  | zero =>
    have e : x = y := h
    simpa [e] using g
  | succ n ih =>
    obtain ⟨d, hs⟩ := h
    rw [Nat.succ_add, Walk]
    exact ⟨d, ih hs⟩

theorem cut (h : A.Walk (n+m) x z) : ∃ y, A.Walk n x y ∧ A.Walk m y z := by
  induction n generalizing x with
  | zero => exact ⟨x, rfl, by simpa using h⟩
  | succ n ih =>
    rw [Nat.succ_add, Walk] at h
    obtain ⟨d, hs⟩ := h
    obtain ⟨y, h₁, h₂⟩ := ih hs
    exact ⟨y, ⟨d, h₁⟩, h₂⟩

theorem repeat_cycle (h : A.Walk p x x) (t : Nat) : A.Walk (t*p) x x := by
  induction t with
  | zero => rw [Nat.zero_mul]; rfl
  | succ t ih => rw [Nat.succ_mul]; exact A.join ih h

/-- Delete segments between repetitions sampled `p` steps apart. -/
theorem shorten (h : A.Walk n x y) (hp : 0 < p) :
    ∃ m t, m < N*p ∧ n = m+t*p ∧ A.Walk m x y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n < N*p
    · exact ⟨n, 0, hs, by simp, h⟩
    have cuts (r : Nat) : ∃ q, r ≤ N → A.Walk (r*p) x q ∧ A.Walk (n-r*p) q y := by
      by_cases hr : r ≤ N
      · have hle := Nat.mul_le_mul_right p hr
        have he : A.Walk (r*p+(n-r*p)) x y := by
          rwa [Nat.add_sub_of_le (by omega : r*p ≤ n)]
        obtain ⟨q, hx, hy⟩ := A.cut he
        exact ⟨q, fun _ => ⟨hx,hy⟩⟩
      · exact ⟨x, fun h => False.elim (hr h)⟩
    let f (i : Nat) := Classical.choose (cuts i)
    obtain ⟨i, j, hij, hj, eq⟩ := collision f
    have e₁ : A.Walk (i*p) x (f i) := (Classical.choose_spec (cuts i) (by omega)).1
    have e₂ : A.Walk (n-j*p) (f j) y := (Classical.choose_spec (cuts j) hj).2
    rw [eq] at e₁
    have he := Nat.mul_lt_mul_of_pos_right hij hp
    have hle := Nat.mul_le_mul_right p hj
    obtain ⟨m, t, hm, ht, g⟩ :=
      ih (i*p+(n-j*p)) (by omega) (A.join e₁ e₂)
    refine ⟨m, t+(j-i), hm, ?_, g⟩
    rw [Nat.add_mul, Nat.sub_mul]
    omega

private def line (d : Fin b) (x : Fin N) : Nat → Fin N
  | 0 => x
  | n+1 => A.step (line d x n) d

private theorem line_walk (d : Fin b) (x : Fin N) (i n : Nat) :
    A.Walk n (A.line d x i) (A.line d x (i+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply A.join (m := 1) ih
    exact ⟨d, rfl⟩

/-- Every state can be followed to a short directed cycle. -/
theorem cycle (hb : 0 < b) (x : Fin N) :
    ∃ i p q, 0 < p ∧ i+p ≤ N ∧ A.Walk i x q ∧ A.Walk p q q := by
  let d : Fin b := ⟨0,hb⟩
  obtain ⟨i, j, hij, hj, eq⟩ := collision (A.line d x)
  refine ⟨i, j-i, A.line d x i, by omega, by omega, ?_, ?_⟩
  · simpa [line] using A.line_walk d x 0 i
  · have h := A.line_walk d x i (j-i)
    rwa [Nat.add_sub_of_le (by omega : i ≤ j), ← eq] at h

/-- At least one accepting path of length `n` starts at `x`. -/
def Hit (n : Nat) (x : Fin N) : Prop := ∃ y, A.Walk n x y ∧ A.final y = true

/-- If an entire level misses the final states at the cutoff, a fixed
reachable state misses infinitely many levels in arithmetic progression. -/
theorem misses_forever (hb : 0 < b) (h : ¬ A.Hit (cutoff N) x) :
    ∃ i p q, 0 < p ∧ i+p ≤ N ∧ A.Walk i x q ∧
      ∀ t, ¬ A.Hit (cutoff N-i+t*p) q := by
  obtain ⟨i, p, q, hp, hi, hpre, hloop⟩ := A.cycle hb x
  refine ⟨i, p, q, hp, hi, hpre, ?_⟩
  rintro t ⟨y, hpath, hy⟩
  obtain ⟨m, r, hm, eq, hshort⟩ := A.shorten hpath hp
  have hle := Nat.mul_le_mul_left N (show p ≤ N by omega)
  have len : i + ((r-t)*p + m) = cutoff N := by
    rw [Nat.sub_mul]
    unfold cutoff at *
    omega
  have he := A.join hpre (A.join (A.repeat_cycle hloop (r-t)) hshort)
  rw [len] at he
  exact h ⟨y, he, hy⟩

/-! ## Executable decision procedure -/

/-- One bit per state indicating whether an accepting suffix of length
`n` exists. The update reads the preceding vector only. -/
def flags (n : Nat) : Vector Bool N :=
  Nat.repeat (fun prev : Vector Bool N =>
    Vector.ofFn fun q => (List.finRange b).any fun d => prev[(A.step q d).val])
    n (Vector.ofFn A.final)

private theorem flags_succ (n : Nat) :
    A.flags (n+1) = Vector.ofFn (fun q =>
      (List.finRange b).any fun d => (A.flags n)[(A.step q d).val]) := rfl

/-- Require the supplied flags at every state reachable in at most
`n` more steps. Unreachable components can be ignored. -/
def checkReach (good : Vector Bool N) (n : Nat) : Vector Bool N :=
  Nat.repeat (fun prev : Vector Bool N =>
    Vector.ofFn fun q => good[q.val] &&
      (List.finRange b).all fun d => prev[(A.step q d).val]) n good

private theorem checkReach_succ (good : Vector Bool N) (n : Nat) :
    A.checkReach good (n+1) = Vector.ofFn (fun q => good[q.val] &&
      (List.finRange b).all fun d => (A.checkReach good n)[(A.step q d).val]) := rfl

/-- Decide bounded gaps using only the three finite tables.
There are `N*N+N` accepting-suffix updates and `N` reachability updates. -/
def check : Bool :=
  let ok := A.checkReach (A.flags (cutoff N)) N
  (List.finRange b).all fun d => d.val == 0 || ok[(A.first d).val]

theorem flags_iff (n : Nat) (x : Fin N) : (A.flags n)[x.val] = true ↔ A.Hit n x := by
  induction n generalizing x with
  | zero => simp [flags, Nat.repeat, Hit, Walk]
  | succ n ih =>
    rw [flags_succ]
    simp only [Vector.getElem_ofFn, List.any_eq_true, List.mem_finRange, true_and, ih]
    constructor
    · rintro ⟨d, y, h, e⟩
      exact ⟨y, ⟨d,h⟩, e⟩
    · rintro ⟨y, h, e⟩
      obtain ⟨d,g⟩ := h
      exact ⟨d, y, g, e⟩

theorem reach_iff (good : Vector Bool N) (n : Nat) (x : Fin N) :
    (A.checkReach good n)[x.val] = true ↔
      ∀ m ≤ n, ∀ y : Fin N, A.Walk m x y → good[y.val] = true := by
  induction n generalizing x with
  | zero => simp [checkReach, Nat.repeat, Walk]
  | succ n ih =>
    rw [checkReach_succ]
    simp only [Vector.getElem_ofFn, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const, ih]
    constructor
    · rintro ⟨hx,h⟩ m hm y hy
      cases m with
      | zero => have e : x = y := hy; exact e ▸ hx
      | succ m =>
        obtain ⟨d, hd⟩ := hy
        exact h d m (by omega) y hd
    · intro h
      refine ⟨h 0 (by omega) x rfl, ?_⟩
      intro d m hm y hy
      exact h (m+1) (by omega) y ⟨d,hy⟩

/-- Reachability after a legal nonzero first digit. -/
def Reachable (x : Fin N) : Prop :=
  ∃ d : Fin b, 0 < d.val ∧ ∃ n, A.Walk n (A.first d) x

theorem check_iff : A.check = true ↔
    ∀ x, A.Reachable x → A.Hit (cutoff N) x := by
  unfold check
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq, reach_iff, flags_iff]
  constructor
  · rintro h x ⟨d, hd, n, hwalk⟩
    obtain ⟨m, t, hm, _, hw⟩ := A.shorten hwalk (by decide : 0 < 1)
    exact (h d).resolve_left (by omega) m (by omega) x hw
  · intro h d
    by_cases he : d.val = 0
    · exact Or.inl he
    · exact Or.inr (fun n _ x hw => h x ⟨d, by omega, n, hw⟩)

/-- A machine given directly by its initial, transition and final tables. -/
def fromTables {b N : Nat} (first : Vector (Fin N) b)
    (next : Vector (Vector (Fin N) b) N) (final : Vector Bool N) : Machine b N where
  first d := first[d.val]
  step q d := next[q.val][d.val]
  final q := final[q.val]

namespace Examples

/-- Accept the even positive integers. -/
def evens : Machine 2 2 :=
  fromTables #v[0,1] #v[#v[0,1], #v[0,1]] #v[true,false]

/-- Accept exactly positive powers of two, including 1. -/
def powers : Machine 2 2 :=
  fromTables #v[1,0] #v[#v[0,1], #v[1,1]] #v[true,false]

/-- The rejecting component is inaccessible from a nonzero first digit. -/
def unreachable : Machine 2 2 :=
  fromTables #v[1,0] #v[#v[0,0], #v[1,1]] #v[true,false]

/-- Acceptance alternates between entire digit lengths. -/
def parityLength : Machine 2 2 :=
  fromTables #v[1,0] #v[#v[1,1], #v[0,0]] #v[true,false]

theorem tests :
    evens.check = true ∧ powers.check = false ∧
    unreachable.check = true ∧ parityLength.check = false := by decide +kernel

end Examples

end Machine

end IMark.Gaps
