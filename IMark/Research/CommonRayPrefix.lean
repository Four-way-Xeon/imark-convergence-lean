import IMark.Research.CommonRayCharges
import IMark.Research.CommonThinSquare

/-!
# The exact logarithmic coefficient of common wins

On the branch where both games fail pointwise, the excess 5W(N)-N
has slope 5*q per ternary digit, up to an additive constant. Otherwise
it eventually exceeds every such slope by the square lower bound.
-/

namespace IMark.Long.CommonRay

open CommonThin Density

variable {n m q r j : Nat}

def excess (N : Nat) := 5*wins 0 N+4-N

theorem excess_eq (N : Nat) : excess N+N=5*wins 0 N+4 :=
  Nat.sub_add_cancel (by have := floor 0 N; omega)

theorem compare (h : n ≤ m) : excess n ≤ excess m+4 := by
  have p := excess_eq n
  have q := excess_eq m
  have r := floor n (m-n)
  have s := total_add bit 0 n (m-n)
  rw [Nat.zero_add,Nat.add_sub_of_le h] at s
  unfold wins at *
  omega

def Linear (q : Nat) :=
  ∃ C, ∀ j N, 3^j ≤ N → N < 3^(j+1) →
    excess N ≤ 5*q*j+C ∧ 5*q*j ≤ excess N+C

theorem Exact.linear (e : Exact q) : Linear q := by
  obtain ⟨B,h⟩ := e
  let a := 120*(B+1)
  have big : 120 ≤ a := by unfold a;omega
  let X (t : Nat) := a*3^t-6
  have lo (t : Nat) : 3^(t+1) ≤ X t := by
    have s := Nat.mul_le_mul_right (3^t) big
    have p := Nat.pow_pos (n := t) (by decide : 0 < 3)
    unfold X
    rw [Nat.pow_succ]
    omega
  have hi (t : Nat) : X t ≤ 3^(t+a) := by
    have s := Nat.mul_le_mul_right (3^t) (Nat.le_of_lt (Nat.lt_pow_self (a := 3) (n := a) (by decide)))
    unfold X
    rw [Nat.add_comm t a,Nat.pow_add]
    omega
  have step (t : Nat) : excess (X (t+1))=excess (X t)+5*q := by
    let m := (B+1)*3^t
    have l : B+1 ≤ m := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have x : X t=120*m-6 := by unfold X a m; rw [Nat.mul_assoc]
    have y : X (t+1)=X t+240*m := by
      unfold X a m
      rw [Nat.pow_succ,← Nat.mul_assoc _ (3^t) 3,Nat.mul_assoc 120]
      unfold m at l
      omega
    have z := h m (by omega)
    have p := excess_eq (X t)
    have r := excess_eq (X (t+1))
    have s := total_add bit 0 (X t) (240*m)
    rw [Nat.zero_add,← y] at s
    rw [← x] at z
    unfold wins at *
    omega
  have sum (t : Nat) : excess (X t)=excess (X 0)+5*q*t := by
    induction t with
    | zero => simp
    | succ t ih => rw [step,ih,Nat.mul_succ]; omega
  refine ⟨excess (X 0)+5*q*a+4,?_⟩
  intro j N lower upper
  have h := compare (Nat.le_trans (Nat.le_of_lt upper) (lo j))
  rw [sum] at h
  refine ⟨by omega,?_⟩
  by_cases small : a ≤ j
  · have e := hi (j-a)
    rw [Nat.sub_add_cancel small] at e
    have p := compare (Nat.le_trans e lower)
    rw [sum] at p
    have i : 5*q*(j-a)+5*q*a=5*q*j := by rw [← Nat.mul_add,Nat.sub_add_cancel small]
    omega
  · have := Nat.mul_le_mul_left (5*q) (Nat.le_of_not_ge small)
    omega

theorem Linear.unique (hq : Linear q) (hr : Linear r) : q=r := by
  obtain ⟨C,p⟩ := hq
  obtain ⟨D,t⟩ := hr
  let i := C+D+1
  have pos : 0 < i := by unfold i;omega
  have lt : 3^i < 3^(i+1) := by
    have := Nat.pow_pos (n := i) (by decide : 0 < 3)
    rw [Nat.pow_succ 3 i]
    omega
  have a := p i (3^i) (Nat.le_refl _) lt
  have b := t i (3^i) (Nat.le_refl _) lt
  by_cases h : q<r
  · have d := Nat.mul_le_mul_right i (show 5*q+1 ≤ 5*r by omega)
    rw [Nat.add_mul,Nat.one_mul] at d
    unfold i at *
    omega
  by_cases h : r<q
  · have d := Nat.mul_le_mul_right i (show 5*r+1 ≤ 5*q by omega)
    rw [Nat.add_mul,Nat.one_mul] at d
    unfold i at *
    omega
  omega

theorem linear_iff : Linear q ↔ Exact q := by
  refine ⟨?_,Exact.linear⟩
  intro lin
  have both : ¬ Rank.Pointwise 1 4 ∧ ¬ Rank.Pointwise 2 3 := by
    have no : ¬(Rank.Pointwise 1 4 ∨ Rank.Pointwise 2 3) := by
      intro some
      obtain ⟨C,p⟩ := lin
      let k := 5*q*82+(C+1)
      have pos : 1 ≤ k := by unfold k;omega
      have a := either_iff.mp some k pos
      have tall : 3^(82*k) < 3^(82*k+1) := by
        have := Nat.pow_pos (n := 82*k) (by decide : 0 < 3)
        rw [Nat.pow_succ]
        omega
      have u := (p _ _ (Nat.le_refl _) tall).1
      have d := excess_eq (3^(82*k))
      have s := Nat.le_mul_of_pos_right (C+1) pos
      have mult : k*k=5*q*(82*k)+(C+1)*k := by
        change (5*q*82+(C+1))*k=_
        rw [Nat.add_mul,Nat.mul_assoc (5*q)]
      omega
    exact ⟨fun a => no (.inl a),fun a => no (.inr a)⟩
  obtain ⟨r,h⟩ := failure_iff_exact.mp both
  rwa [lin.unique h.linear]

/-- A common, unconditional asymptotic lower slope. The additive
constant here is existential. -/
theorem unconditional :
    ∃ C, ∀ j N, 3^j ≤ N → N+4000*j ≤ 5*wins 0 N+C := by
  by_cases h : Rank.Pointwise 1 4 ∨ Rank.Pointwise 2 3
  · refine ⟨4000*(82*328001)+4,?_⟩
    intro j N lo
    by_cases small : j ≤ 82*328001
    · have := floor 0 N
      omega
    · have e := square h (k := j/82) (by omega)
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 82*(j/82) ≤ j)) lo)
      have := Nat.mul_le_mul_right (j/82) (show 328001 ≤ j/82 by omega)
      omega
  · obtain ⟨q,p⟩ := failure_iff_exact.mp ⟨fun u => h (.inl u),fun u => h (.inr u)⟩
    obtain ⟨C,qeq⟩ := p.linear
    refine ⟨C+8,?_⟩
    intro j N lo
    have tall : 3^j < 3^(j+1) := by
      have := Nat.pow_pos (n := j) (by decide : 0 < 3)
      rw [Nat.pow_succ 3 j]
      omega
    have := (qeq _ _ (Nat.le_refl _) tall).2
    have := Nat.mul_le_mul_right j (show 4000 ≤ 5*q by have := p.lower; omega)
    have := compare lo
    have := excess_eq N
    omega

end IMark.Long.CommonRay
