import Std

/-!
# A small kernel-reducible resolution checker

A clause is a natural number. Bits `2*k` and `2*k+1` represent a positive
and a negative occurrence of atom `k`. The only logical operation deletes
opposite literals from two clauses and takes their union. Deleting a
literal which was absent is harmless.

Each row of a book has a claimed clause and a stack program deriving it
from inputs and strictly earlier rows. A failed reference clears the stack.
Every accepted result must be the only clause left on the stack. The
checker only needs soundness, so missing steps or an insufficient fuel
limit cannot produce a contradiction from satisfiable premises.
-/

namespace IMark.Long.Rank.Transfer.Check

abbrev Clause := Nat
abbrev Env := Nat → Bool

def pos (k : Nat) := 1 <<< (2*k)
def neg (k : Nat) := 1 <<< (2*k+1)
def top := pos 0 ||| neg 0

def Holds (f : Env) (c : Clause) : Prop :=
  ∃ k, c.testBit (if f k then 2*k else 2*k+1) = true

variable {f : Env} {a b k n i : Nat}

@[simp] theorem holds_empty : ¬ Holds f 0 := by simp [Holds]

@[simp] theorem holds_pos : Holds f (pos k) ↔ f k = true := by
  simp only [Holds, pos, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨x,h⟩
    split at h
    · rwa [show k = x by omega]
    · omega
  · intro h
    exact ⟨k, by simp [h]⟩

@[simp] theorem holds_neg : Holds f (neg k) ↔ f k = false := by
  simp only [Holds, neg, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨x,h⟩
    split at h
    · omega
    · have : f x = false := by cases e : f x <;> simp_all
      rwa [show k = x by omega]
  · intro h
    exact ⟨k, by simp [h]⟩

@[simp] theorem holds_union : Holds f (a ||| b) ↔ Holds f a ∨ Holds f b := by
  simp [Holds, Nat.testBit_or, exists_or]

@[simp] theorem holds_top : Holds f top := by
  simp [top]

private def drop (x l : Nat) := x ^^^ (x &&& (1 <<< l))

private theorem keep (h : Holds f a) (hl : ∀ x, (if f x then 2*x else 2*x+1) ≠ k) :
    Holds f (drop a k) := by
  obtain ⟨x,h⟩ := h
  refine ⟨x, ?_⟩
  rw [drop, Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [h, Ne.symm (hl x)]

-- Bit k is deleted from the top, its complement from the next clause.
private def resolve (x y k : Nat) : Nat :=
  if k % 2 = 0 then drop x k ||| drop y (k+1)
  else drop x k ||| drop y (k-1)

private theorem resolve_ok (ha : Holds f a) (hb : Holds f b) :
    Holds f (resolve a b k) := by
  have alt (x : Nat) (e : (if f x then 2*x else 2*x+1) = k) :
      x = k/2 := by split at e <;> omega
  by_cases pos : ∀ x, (if f x then 2*x else 2*x+1) ≠ k
  · unfold resolve
    split <;> exact holds_union.mpr (Or.inl (keep ha pos))
  · simp at pos
    obtain ⟨x,hx⟩ := pos
    have := alt x hx
    unfold resolve
    split
    · refine holds_union.mpr (Or.inr (keep hb ?_))
      intro z hz
      have e : z = x := by split at hz <;> omega
      rw [e, hx] at hz
      omega
    · refine holds_union.mpr (Or.inr (keep hb ?_))
      intro z hz
      have e : z = x := by split at hz <;> omega
      rw [e, hx] at hz
      omega

/-- A compressed clause followed by a compressed proof program. -/
structure Row where
  clause : Nat
  steps : Nat

/-- Binary lookup tree. Addresses are read least-significant bit first. -/
inductive Book
  | leaf (row : Row)
  | node (left right : Book)

def Book.get : Book → Nat → Row
  | .leaf row, _ => row
  | .node x y, i => if i%2 = 0 then x.get (i/2) else y.get (i/2)

/-- Radices and opcode boundaries. The soundness proof needs no
side conditions on any of these constants. -/
structure Coding where
  literalBase : Nat
  wordBase : Nat
  reference : Nat
  resolve : Nat

/-- Three hex digits per signed literal and four per instruction. -/
def compact : Coding := ⟨0x1000, 0x10000, 0xe000, 0xf000⟩

/-- Four hex digits per signed literal and six per instruction. -/
def wide : Coding := ⟨0x10000, 0x1000000, 0xe00000, 0xf00000⟩

-- This representation is allowed to be lossy because we check the result.
private def expand (fmt : Coding) : Nat → Nat → Clause
  | 0, _ => 0
  | n+1, t =>
    if t = 0 then 0 else (1 <<< (t%fmt.literalBase)) ||| expand fmt n (t/fmt.literalBase)

def read (fmt : Coding) (book : Book) (i : Nat) : Clause := expand fmt 256 (book.get i).clause

private def step (fmt : Coding) (input : Nat → Clause) (book : Book) (lim u : Nat)
    (s : List Clause) : List Clause :=
  if u < fmt.reference then input u :: s
  else if u < fmt.resolve then
    if u-fmt.reference < lim then read fmt book (u-fmt.reference) :: s else []
  else match s with
    | x::y::t => resolve x y (u-fmt.resolve) :: t
    | _ => []

private def run (fmt : Coding) (input : Nat → Clause) (book : Book) (lim : Nat) :
    Nat → Nat → List Clause → List Clause
  | 0, _, s => s
  | n+1, t, s =>
    if t = 0 then s else run fmt input book lim n (t/fmt.wordBase) (step fmt input book lim (t%fmt.wordBase) s)

variable {fmt : Coding} {input : Nat → Clause} {book : Book} {lim : Nat}

private theorem step_ok (hg : ∀ i, Holds f (input i))
    (hb : ∀ i, i < lim → Holds f (read fmt book i)) (u : Nat) {s : List Clause}
    (hs : ∀ x ∈ s, Holds f x) : ∀ x ∈ step fmt input book lim u s, Holds f x := by
  unfold step
  split
  · simp only [List.forall_mem_cons]
    exact ⟨hg _, hs⟩
  split
  · split
    · simp only [List.forall_mem_cons]
      exact ⟨hb _ (by assumption), hs⟩
    · simp
  split
  · simp only [List.forall_mem_cons] at *
    exact ⟨resolve_ok hs.1 hs.2.1, hs.2.2⟩
  · simp

private theorem run_ok (hg : ∀ i, Holds f (input i))
    (hb : ∀ i, i < lim → Holds f (read fmt book i)) (fuel t : Nat) (s : List Clause)
    (hs : ∀ x ∈ s, Holds f x) :
    ∀ x ∈ run fmt input book lim fuel t s, Holds f x := by
  induction fuel generalizing t s with
  | zero => exact hs
  | succ n ih =>
    rw [run]
    split
    · exact hs
    · exact ih _ _ (step_ok hg hb _ hs)

private def rowOK (fmt : Coding) (input : Nat → Clause) (book : Book) (i : Nat) : Bool :=
  match run fmt input book i 4096 (book.get i).steps [] with
  | [x] => x == read fmt book i
  | _ => false

private theorem row_ok (hg : ∀ i, Holds f (input i))
    (hb : ∀ i, i < lim → Holds f (read fmt book i)) (h : rowOK fmt input book lim = true) :
    Holds f (read fmt book lim) := by
  have hs := run_ok hg hb 4096 (book.get lim).steps [] (by simp)
  unfold rowOK at h
  split at h
  · rename_i x e
    rw [e] at hs
    exact (beq_iff_eq.mp h) ▸ hs x List.mem_cons_self
  · contradiction

/-- Check every row in a half-open range. -/
def verify (fmt : Coding) (input : Nat → Clause) (book : Book) : Nat → Nat → Bool
  | _, 0 => true
  | start, count+1 => rowOK fmt input book start && verify fmt input book (start+1) count

theorem join {p q r : Nat} (h₁ : verify fmt input book p q = true)
    (h₂ : verify fmt input book (p+q) r = true) :
    verify fmt input book p (q+r) = true := by
  induction q generalizing p with
  | zero => simpa using h₂
  | succ q ih =>
    rw [Nat.succ_add, verify, Bool.and_eq_true]
    rw [verify, Bool.and_eq_true] at h₁
    exact ⟨h₁.1, ih h₁.2 (by rwa [show p+1+q = p+q.succ by omega])⟩

private theorem row_at {p q : Nat} (h : verify fmt input book p q = true)
    (lo : p ≤ i) (hi : i < p+q) : rowOK fmt input book i = true := by
  induction q generalizing p with
  | zero => omega
  | succ q ih =>
    rw [verify, Bool.and_eq_true] at h
    by_cases e : i = p
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega) (by omega)

theorem contradiction_of_book (hg : ∀ i, Holds f (input i))
    (hv : verify fmt input book 0 (n+1) = true) (hn : read fmt book n = 0) : False := by
  have h (i) (hi : i ≤ n) : Holds f (read fmt book i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      exact row_ok hg (fun j hj => ih j hj (by omega)) (row_at hv (by omega) (by omega))
  have := h n (Nat.le_refl _)
  rw [hn] at this
  exact holds_empty this

end IMark.Long.Rank.Transfer.Check
