import IMark.Research.ComplexityDriverStars
import IMark.LongGenerate

/-!
# Certifying lower bounds on the sizes of outcome automata

If two nonzero prefixes lead to one digit state, their aligned outcome
blocks of the same power length agree. A certificate sorts selected
prefixes by their packed block values. Checking strict increase is
linear in the number of prefixes. The data generator is untrusted:
prefixOK validates the represented game outcomes independently.
-/

namespace IMark.Driven.Distinct

open IMark.Blocks IMark.Long

variable {u v b L P x y i k N : Nat} {p : Plane} {xs : List Nat}

def key (p : Plane) (P x : Nat) := read p (P*x) &&& ((1 <<< P)-1)

/-- Initial comparison value 0, subsequent comparison values block+1. -/
def rising (p : Plane) (P L : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | z, x::xs =>
    let t := key p P x + 1
    decide (0 < x ∧ P*x+P ≤ width*L ∧ z < t) && rising p P L t xs

theorem rising_spec {z : Nat} (h : rising p P L z xs = true) :
    (∀ x ∈ xs, 0 < x ∧ P*x+P ≤ width*L ∧ z < key p P x + 1) ∧
    xs.Pairwise (fun x y => key p P x < key p P y) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,h₂⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · have := h₁ y hy
        exact ⟨this.1,this.2.1,Nat.lt_trans h.1.2.2 this.2.2⟩
    · intro y hy
      exact Nat.lt_of_succ_lt_succ (h₁ y hy).2.2

theorem key_eq (hu : 0 < u) (hv : u < v) (hw : v ≤ width) (hp : P ≤ width)
    (h : prefixOK u v L p = true) (hx : P*x+P ≤ width*L) (hy : P*y+P ≤ width*L)
    (he : ∀ i < P, value u v (P*x+i) = 0 ↔ value u v (P*y+i) = 0) :
    key p P x = key p P y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [key,Nat.testBit_and,Nat.shiftLeft_eq 1 P,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < P
  · rw [read_bit _ _ (by omega),read_bit _ _ (by omega)]
    congr 1
    exact Bool.eq_iff_iff.mpr ((true_bits hu hv hw h (by omega)).trans
      ((he i hi).trans (true_bits hu hv hw h (by omega)).symm))
  · simp [hi]

def check (u v L P n : Nat) (p : Plane) (xs : List Nat) : Bool :=
  prefixOK u v L p && decide (n ≤ xs.length) && rising p P L 0 xs

/-- Works for any state map under the common-suffix implication.
There is no restriction on how the first digits or leading zeroes behave. -/
theorem states {n : Nat} (hu : 0 < u) (hv : u < v) (hw : v ≤ width) (hp : P ≤ width)
    (hc : check u v L P n p xs = true) (f : Nat → Fin N)
    (he : ∀ x y, 0 < x → 0 < y → f x = f y → ∀ i < P,
      value u v (P*x+i) = 0 ↔ value u v (P*y+i) = 0) : n ≤ N := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨h,hn⟩,ht⟩ := hc
  obtain ⟨all,strict⟩ := rising_spec ht
  have nd : (xs.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ strict
    intro x y hx hy hlt e
    have h₁ := all x hx
    have h₂ := all y hy
    exact Nat.ne_of_lt hlt (key_eq hu hv hw hp h h₁.2.1 h₂.2.1 (he x y h₁.1 h₂.1 e))
  have hs : xs.map f ⊆ List.finRange N := fun _ _ => List.mem_finRange _
  exact Nat.le_trans hn (by simpa using nd.length_le_of_subset hs)

/-- The certificate conclusion abstracted over all proposed prefix states. -/
def Lower (u v P n : Nat) : Prop :=
  ∀ N (f : Nat → Fin N), (∀ x y, 0 < x → 0 < y → f x = f y → ∀ i < P,
    value u v (P*x+i) = 0 ↔ value u v (P*y+i) = 0) → n ≤ N

theorem certified {n : Nat} (data : List Nat × Nat × Nat) (indices : List Nat)
    (hu : 0 < u) (hv : u < v) (hw : v ≤ width) (hp : P ≤ width)
    (h : check u v L P n (fun j => data.1[j]?.getD 0) indices = true) :
    Lower u v P n := fun _ => states hu hv hw hp h

theorem candidate {n : Nat} (C : Candidate b N) (hb : 1 < b) (h₀ : C.Leading hb)
    (hc : ∀ m, C.val hb m = 0 ↔ value u v m = 0)
    (h : Lower u v (b^k) n) : n ≤ N := by
  apply h N (C.run hb)
  intro x y _ _ he i hi
  have eq {k i : Nat} (h : i < b^k) :
      C.run hb (b^k*x+i) = C.run hb (b^k*y+i) := by
    induction k generalizing i with
    | zero => simpa [show i = 0 by simpa using h] using he
    | succ k ih =>
      have hlt : i/b < b^k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rwa [Nat.pow_succ] at h
      let a : Fin b := ⟨i%b,Nat.mod_lt _ (by omega)⟩
      have e (z : Nat) : b^(k+1)*z+i = b*(b^k*z+i/b)+a.val := by
        rw [Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
        exact congrArg (b*(b^k*z) + ·) (Nat.div_add_mod i b).symm
      rw [e x,e y,C.advance hb h₀,C.advance hb h₀,ih hlt]
  rw [← hc,← hc,Candidate.val,Candidate.val,eq hi]

/-- Untrusted sorting of aligned blocks. All comparisons are rechecked. -/
private def select (u v L P : Nat) : List Nat := Id.run do
  let z := (make u v (2*width*L) 0).1
  let mut keys := #[]
  for x in [1:z.size/P] do
    let mut w := 0
    for i in [:P] do
      if z[P*x+i]?.getD false then w := w ||| (1 <<< i)
    keys := keys.push (w,x)
  let sorted := keys.qsort (fun a b => a.1 < b.1)
  let mut out := #[]
  let mut last := 0
  for (w,x) in sorted do
    if last < w+1 then
      out := out.push x
      last := w+1
  return out.toList

open Lean Elab Term in
elab "aligned% " u:num v:num "," L:num "," P:num : term => do
  let indices := select u.getNat v.getNat L.getNat P.getNat
  Lean.Meta.mkListLit (Lean.mkConst ``Nat) (indices.map Lean.mkRawNatLit)

end IMark.Driven.Distinct
