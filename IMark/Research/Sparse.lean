import IMark.Scatter
import IMark.Certificate
import IMark.LongGame

/-!
# Sparse certificates for true zero positions

A window stores one bit per heap, with the bit at its left endpoint in
the units place. A claim about a distant interval can be justified by two
shorter intervals containing the relevant division followers. We never
assume that a universal convergence time is known.

The proof checker separately validates the two incoming windows, the
short prefix on which all possible initial histories coalesce, and the
remaining binary recurrence. Only an interval starting at zero needs
the ordinary boundary condition of the game.
-/

namespace IMark.Long.Sparse

open Bits

variable {u v a b m i j d n k r x y s ds : Nat} {f : Nat → Nat}

/-- A claim about the positions in [start, start + size). -/
structure Window where
  start : Nat
  size : Nat
  bits : Nat
  deriving Inhabited

def Known (u v : Nat) (p : Window) : Prop :=
  ∀ i, i < p.size → (p.bits.testBit i = true ↔ value u v (p.start+i) = 0)

def Gates (u v a n ds : Nat) : Prop :=
  ∀ i, i < n → (ds.testBit i = true ↔ 0 ∈ divValues u v (a+i))

/-- The window at p must cover every quotient used in the new interval.
We ask for the left endpoint to lie on both division grids. -/
def covers (a n d : Nat) (p : Window) : Bool :=
  decide (p.start ≤ a/d ∧ a+n ≤ d*(p.start+p.size))

def align (a d : Nat) (p : Window) : Nat :=
  p.bits >>> (a/d - p.start)

/-- Spread both incoming words along their exact-division grids. -/
def expand (n x y : Nat) : Nat :=
  striped 2 (n.log2+1) 1 x ||| striped 3 (n.log2+1) 1 y

def signals (a n : Nat) (p q : Window) : Nat :=
  expand n (align a 2 p) (align a 3 q)

private theorem expansion (hi : i < n) :
    (expand n x y).testBit i = true ↔
    (2 ∣ i ∧ x.testBit (i/2) = true) ∨ (3 ∣ i ∧ y.testBit (i/3) = true) := by
  have := Nat.lt_log2_self (n := n)
  rw [expand, Nat.testBit_or, Bool.or_eq_true,
    striped_eq_spread (by decide), striped_eq_spread (by decide),
    spread_spec (by decide), spread_spec (by decide)]
  simp only [show i < 2 * 2^(n.log2+1) by omega, show i < 3 * 2^(n.log2+1) by omega,
    true_and]

private theorem aligned {p : Window} (hd : 0 < d) (ha : d ∣ a)
    (hp : Known u v p) (hc : covers a n d p = true) (hi : i < n) :
    (align a d p).testBit (i/d) = true ↔ value u v ((a+i)/d) = 0 := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true hc
  have h₃ : (a+i)/d = a/d + i/d := by
    obtain ⟨t,ht⟩ := ha
    rw [ht, Nat.mul_add_div hd, Nat.mul_div_cancel_left _ hd]
  have h₄ : (a+i)/d < p.start+p.size := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
    omega
  rw [align, Nat.testBit_shiftRight, hp _ (by omega),
    show p.start+(a/d-p.start+i/d) = (a+i)/d by omega]

theorem incoming {p q : Window} (ha : 0 < a) (h6 : 6 ∣ a)
    (hp : Known u v p) (hq : Known u v q)
    (h₂ : covers a n 2 p = true) (h₃ : covers a n 3 q = true) :
    Gates u v a n (signals a n p q) := by
  intro i hi
  rw [signals, expansion hi, aligned (by decide) (by omega) hp h₂ hi,
    aligned (by decide) (by omega) hq h₃ hi, divValues, List.mem_map]
  constructor
  · rintro (⟨hd,h⟩|⟨hd,h⟩)
    · exact ⟨_, mem_divisions.mpr ⟨2, by decide, by decide, by omega, by omega, rfl⟩, h⟩
    · exact ⟨_, mem_divisions.mpr ⟨3, by decide, by decide, by omega, by omega, rfl⟩, h⟩
  · rintro ⟨t,ht,hz⟩
    obtain ⟨d,hd,_,_,hdv,rfl⟩ := mem_divisions.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl
    · exact Or.inl ⟨by omega,hz⟩
    · exact Or.inr ⟨by omega,hz⟩

/-- At the origin recompute the division signals from the very same
candidate prefix. Clear the spurious division at heap zero. -/
def baseOK (u v n x : Nat) : Bool :=
  x == flipLow n ((x <<< v) ||| (x <<< u) ||| ((expand n x x >>> 1) <<< 1))

private theorem base_div (hi : i < n) :
    ((expand n x x >>> 1) <<< 1).testBit i = true ↔
    ∃ q ∈ divisions [2,3] i, x.testBit q = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
  by_cases h : i = 0
  · simp [h, mem_divisions]
  rw [show 1+(i-1) = i by omega, expansion hi]
  constructor
  · rintro ⟨hp, ⟨hd,hz⟩|⟨hd,hz⟩⟩
    · exact ⟨_, mem_divisions.mpr ⟨2, by decide, by decide, hp, hd, rfl⟩, hz⟩
    · exact ⟨_, mem_divisions.mpr ⟨3, by decide, by decide, hp, hd, rfl⟩, hz⟩
  · rintro ⟨q,hq,hz⟩
    obtain ⟨d,hd,_,hp,hdv,rfl⟩ := mem_divisions.mp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl
    · exact ⟨hp, Or.inl ⟨hdv,hz⟩⟩
    · exact ⟨hp, Or.inr ⟨hdv,hz⟩⟩

theorem base_sound (hu : 0 < u) (hv : u < v) (hok : baseOK u v n x = true) :
    Known u v ⟨0,n,x⟩ := by
  have he := beq_iff_eq.mp hok
  intro i hi
  change x.testBit i = true ↔ value u v (0+i) = 0
  rw [Nat.zero_add]
  change i < n at hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hh : x.testBit i = true ↔ ¬ ∃ q ∈ moves u v i, x.testBit q = true := by
      conv => lhs; rw [he]
      rw [flipLow_spec hi, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        base_div hi, or_assoc]
      by_cases hs : v ≤ i <;> by_cases ht : u ≤ i <;>
        simp [moves, IMark.moves, hu, show 0 < v by omega, hs, ht]
    rw [hh, value_eq, mex_eq_zero_iff, List.mem_map]
    apply not_congr
    exact exists_congr fun q => and_congr_right fun hq =>
      ih q (smaller hq) (Nat.lt_trans (smaller hq) hi)

/-- The first v bits are unrestricted. Higher bits satisfy the NOR
recurrence up to the right endpoint. -/
def runOK (u v n ds x : Nat) : Bool :=
  x >>> v == flipLow n ((x <<< v) ||| (x <<< u) ||| ds) >>> v

private theorem run_step (hv : u < v) (hd : Gates u v a n ds)
    (hr : runOK u v n ds x = true) (hi : i < n) (hl : v ≤ i) :
    x.testBit i = true ↔ ¬(x.testBit (i-v) = true ∨ x.testBit (i-u) = true ∨
      0 ∈ divValues u v (a+i)) := by
  have h := congrArg (fun y : Nat => y.testBit (i-v)) (beq_iff_eq.mp hr)
  simp only [Nat.testBit_shiftRight, Nat.add_sub_cancel' hl] at h
  rw [h, flipLow_spec hi, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, hd _ hi]
  simp [hl, show u ≤ i by omega, or_assoc]

/-- Equality on v consecutive positions propagates through the checked word. -/
theorem run_sound (hu : 0 < u) (hv : u < v) (hd : Gates u v a n ds)
    (hr : runOK u v n ds x = true) (hf : Follows u v a f)
    (hw : ∀ j, j < v → (x.testBit (r+j) = true ↔ f (a+(r+j)) = 0))
    (hi : i < n) (hl : r ≤ i) :
    x.testBit i = true ↔ f (a+i) = 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hs : i < r+v
    · simpa only [Nat.add_sub_cancel' hl] using hw (i-r) (by omega)
    rw [run_step hv hd hr hi (by omega), ih (i-v) (by omega) (by omega) (by omega),
      ih (i-u) (by omega) (by omega) (by omega), hf (a+i) (by omega),
      mex_eq_zero_iff, List.mem_cons, List.mem_cons,
      show a+i-v = a+(i-v) by omega, show a+i-u = a+(i-u) by omega]
    simp [eq_comm]
/-- A binary word of length v is represented by a number below 2^v. -/
private theorem pack_exists (v : Nat) (p : Nat → Bool) :
    ∃ s < 2^v, ∀ j, j < v → s.testBit j = p j := by
  induction v generalizing p with
  | zero => exact ⟨0, by decide, by omega⟩
  | succ v ih =>
    obtain ⟨s,hs,h⟩ := ih (fun i => p (i+1))
    refine ⟨2*s+(p 0).toNat, ?_, ?_⟩
    · rw [Nat.pow_succ]
      cases p 0 <;> simp <;> omega
    intro j hj
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases p 0 <;> simp [Bool.toNat]
    | succ j =>
      rw [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2),
        show (p 0).toNat / 2 = 0 by cases p 0 <;> decide, Nat.add_zero]
      exact h j (by omega)

/-- A row for each initial word s. After r shifts their last v values
must be exactly the corresponding v bits of the selected output word. -/
def routeOK (u v r ds : Nat) (out : Nat → Nat) (rows : List Nat) : Bool :=
  (List.range (2^v)).all fun s =>
    let y := rows[s]?.getD 0
    (y % 2^v == s) && runOK u v (r+v) ds y && (y >>> r == (out s >>> r) % 2^v)

/-- Local forgetting is a checkable fact about this particular word.
No synchronization hypothesis is used, even for arbitrary initial values. -/
theorem route_sound {out : Nat → Nat} {rows : List Nat} (hu : 0 < u) (hv : u < v)
    (hd : Gates u v a n ds) (hr : r+v ≤ n) (hm : routeOK u v r ds out rows = true)
    (hf : Follows u v a f) :
    ∃ s < 2^v, (∀ j, j < v → (s.testBit j = true ↔ f (a+j) = 0)) ∧
      ∀ j, j < v → ((out s).testBit (r+j) = true ↔ f (a+(r+j)) = 0) := by
  obtain ⟨s,hs,h⟩ := pack_exists v (fun i => decide (f (a+i) = 0))
  have ht := List.all_eq_true.mp hm s (List.mem_range.mpr hs)
  let y := rows[s]?.getD 0
  change ((y % 2^v == s) && runOK u v (r+v) ds y &&
    (y >>> r == (out s >>> r) % 2^v)) = true at ht
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := ht
  have hs' : ∀ i, i < v → (y.testBit (0+i) = true ↔ f (a+(0+i)) = 0) := by
    intro i hi
    have hs'' := h _ hi
    rw [← h₀, Nat.testBit_mod_two_pow] at hs''
    simpa [hi] using Bool.eq_iff_iff.mp hs''
  refine ⟨s,hs,fun j hj => ?_,?_⟩
  · simpa using Bool.eq_iff_iff.mp (h j hj)
  intro j hj
  have hxy := congrArg (fun t : Nat => t.testBit j) h₂
  simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] at hxy
  rw [← hxy]
  have hd' : Gates u v a (r+v) ds := fun i hi => hd i (by omega)
  exact run_sound hu hv hd' h₁ hf hs' (by omega) (by omega)

def mergeOK (u v r ds x : Nat) (rows : List Nat) : Bool :=
  routeOK u v r ds (fun _ => x) rows

theorem merge_sound {rows : List Nat} (hu : 0 < u) (hv : u < v)
    (hd : Gates u v a n ds) (hr : r+v ≤ n) (hm : mergeOK u v r ds x rows = true)
    (hf : Follows u v a f) :
    ∀ j, j < v → (x.testBit (r+j) = true ↔ f (a+(r+j)) = 0) := by
  obtain ⟨_,_,_,he⟩ := route_sound (out := fun _ => x) hu hv hd hr hm hf
  exact he

/-- One line of a certificate. The two references count backwards from
the next line of the list. Multiple lines can share a common input. -/
structure Line where
  start : Nat
  size : Nat
  skip : Nat
  bits : Nat
  rows : List Nat
  half : Nat
  third : Nat

def Line.out (l : Line) : Window :=
  if l.start = 0 then ⟨0, l.size, l.bits⟩
  else ⟨l.start+l.skip, l.size-l.skip, l.bits >>> l.skip⟩

def get : List Line → Nat → Window
  | [], _ => ⟨0,0,0⟩
  | h::_, 0 => h.out
  | _::t, i+1 => get t i

def Line.check (l : Line) (u v : Nat) (p q : Window) : Bool :=
  if l.start = 0 then baseOK u v l.size l.bits
  else
    let g := signals l.start l.size p q
    decide (6 ∣ l.start ∧ l.skip+v ≤ l.size) &&
      covers l.start l.size 2 p && covers l.start l.size 3 q &&
      mergeOK u v l.skip g l.bits l.rows && runOK u v l.size g l.bits

theorem Line.sound {p q : Window} (l : Line) (hu : 0 < u) (hv : u < v)
    (hp : Known u v p) (hq : Known u v q) (h : l.check u v p q = true) :
    Known u v l.out := by
  unfold Line.check at h
  unfold Line.out
  by_cases ha : l.start = 0
  · rw [ite_eq_left ha] at h ⊢
    exact base_sound hu hv h
  rw [ite_eq_right ha] at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h₆,hr⟩,h₂⟩,h₃⟩,hm⟩,hx⟩ := h
  have hd := incoming (by omega) h₆ hp hq h₂ h₃
  have hf := real_follows hu hv l.start
  have he := merge_sound hu hv hd hr hm hf
  intro i hi
  change i < l.size-l.skip at hi
  change (l.bits >>> l.skip).testBit i = true ↔ value u v (l.start+l.skip+i) = 0
  rw [Nat.testBit_shiftRight, Nat.add_assoc]
  exact run_sound hu hv hd hx hf he (by omega) (by omega)

/-- The graph is acyclic by construction. A missing reference returns
an empty window, which carries no usable information. -/
def checked (u v : Nat) : List Line → Bool
  | [] => true
  | l::ls => l.check u v (get ls l.half) (get ls l.third) && checked u v ls

/-- Any window read from a checked graph agrees with the true game. -/
theorem checked_sound {ls : List Line} (hu : 0 < u) (hv : u < v)
    (h : checked u v ls = true) (j : Nat) : Known u v (get ls j) := by
  induction ls generalizing j with
  | nil =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | cons l ls ih =>
    rw [checked, Bool.and_eq_true] at h
    cases j with
    | zero => exact l.sound hu hv (ih h.2 _) (ih h.2 _) h.1
    | succ j => exact ih h.2 j
/-- A fully specified mex trajectory with zero bits given initially by x.
Choosing 0 or 1 at each seed is legal whenever the start is at least v. -/
def trial (u v a x m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a+v ≤ m then
    mex (trial u v a x (m-v) :: trial u v a x (m-u) :: divValues u v m)
  else if x.testBit (m-a) then 0 else 1
termination_by m
decreasing_by all_goals omega

theorem trial_legal (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (x : Nat) :
    Legal u v a (trial u v a x) := by
  constructor
  · intro m hm
    rw [trial, ite_eq_left ⟨hu,hv,hm⟩]
  · intro m hm ht
    rw [trial, ite_eq_right (by omega)]
    simp only [moves, ite_eq_left (by omega : 0 < v ∧ v ≤ m), List.length_cons]
    split <;> omega

private theorem trial_sound (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hd : Gates u v a n ds) (hx : runOK u v n ds x = true) (hi : i < n) :
    x.testBit i = true ↔ trial u v a x (a+i) = 0 := by
  apply run_sound (r := 0) hu hv hd hx (trial_legal hu hv ha x).1 _ hi (Nat.zero_le i)
  intro j hj
  rw [trial, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  cases x.testBit (0+j) <;> simp

theorem disagreement (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hd : Gates u v a n ds) (hx : runOK u v n ds x = true) (hy : runOK u v n ds y = true)
    (hi : i < n) (h : x.testBit i ≠ y.testBit i) :
    ∀ c, PaperBound u v c → i+1 ≤ c := by
  intro c hc
  by_cases hl : c ≤ i
  · have he := hc.tail hu hv (trial_legal hu hv ha x) (trial_legal hu hv ha y)
      (m := a+i) (by omega)
    apply False.elim
    apply h
    apply Bool.eq_iff_iff.mpr
    rw [trial_sound hu hv ha hd hx hi, trial_sound hu hv ha hd hy hi, he]
  · omega

/-- Check a pair of traces at an arbitrary initial heap. The first two
entries in the graph supply its half and third. A padding of at most
five positions aligns the two division grids. -/
def witness (u v a n : Nat) (ls : List Line) (x y : Nat) : Bool :=
  let b := a - a%6
  let w := n + a%6
  let p := get ls 0
  let q := get ls 1
  let ds := signals b w p q >>> (a%6)
  checked u v ls && covers b w 2 p && covers b w 3 q &&
    runOK u v n ds x && runOK u v n ds y && x.testBit (n-1) != y.testBit (n-1)

/-- A disagreement at the last position of a checked sparse witness
forces every proposed paper bound to be at least its length. -/
theorem lower {ls : List Line} (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hal : 6 ≤ a) (hn : 0 < n) (h : witness u v a n ls x y = true) :
    ∀ c, PaperBound u v c → n ≤ c := by
  simp only [witness, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hls,h₂⟩,h₃⟩,hx⟩,hy⟩,hne⟩ := h
  have hg := incoming (by omega) (by omega)
    (checked_sound hu hv hls 0) (checked_sound hu hv hls 1) h₂ h₃
  have hd : Gates u v a n (signals (a-a%6) (n+a%6) (get ls 0) (get ls 1) >>> (a%6)) := by
    intro i hi
    rw [Nat.testBit_shiftRight, hg _ (by omega), show a-a%6+(a%6+i) = a+i by omega]
  have h' := disagreement hu hv ha hd hx hy (by omega) hne
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h'

end IMark.Long.Sparse
