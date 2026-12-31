import IMark.Research.Twin23
import IMark.Research.UnitPeriod
import IMark.Research.ComplexityAutomatic

/-!
# Two consequences of parity recognition

For every odd shift, the same lower bound applies to the number of
disagreements on any sufficiently late interval. In an odd base,
every reachable state of an automaton recognizing the zero positions
must retain the input parity. No common suffix can merge prefixes of
opposite parity. This leaves open machines that do record parity.
-/

namespace IMark.Long.Twin23

open Density Complexity Matching

variable {a c p N b m n k i : Nat} {f : Nat → Nat}

/-- The denominator is independent of the size of the odd shift p. -/
theorem odd_defects (hc : PaperBound 2 3 c) (ha : 9000 ≤ a)
    (odd : p%2 = 1) (N : Nat) :
    N/(c+279) ≤ total (defect 2 3 p) a N := by
  let d := defect 2 3 p
  let W := c+279
  have one (x : Nat) (hx : a ≤ x) : 1 ≤ total d x W := by
    apply Nat.le_of_not_gt
    intro small
    have eq : x%2 = (x+p)%2 := by
      apply parity hc (by omega) (by omega)
      intro j hj
      have cut := total_add d x j (c+278-j+1)
      have term : total d (x+j) (c+278-j+1) =
          d (x+j) + total d (x+j+1) (c+278-j) := rfl
      rw [show j+(c+278-j+1) = W by unfold W; omega,term] at cut
      have zero : d (x+j) = 0 := by omega
      unfold d defect at zero
      rw [Nat.add_right_comm x p]
      split at zero
      · assumption
      · exact (Nat.one_ne_zero zero).elim
    omega
  have many (t : Nat) : t ≤ total d a (W*t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [Nat.mul_succ,total_add]
      exact Nat.add_le_add ih (one _ (by omega))
  have cut := total_add d a (W*(N/W)) (N%W)
  rw [Nat.div_add_mod] at cut
  exact Nat.le_trans (many (N/W)) (by rw [cut]; omega)

section Digits

variable (M : DigitMachine b N f) (hb : 1 < b) (odd : b%2 = 1)
  (reads : ∀ n, value 2 3 n = 0 ↔ f n = 0) (hc : PaperBound 2 3 c)

include M hb odd reads hc

/-- Appending sufficiently many arbitrary digits exposes parity
in the output word of any positive prefix. -/
theorem state_parity (hm : 0 < m) (hn : 0 < n) (eq : M.state m = M.state n) :
    m%2 = n%2 := by
  let k := c+9000
  have width : k < b^k := Nat.lt_pow_self hb
  have hm' := Nat.le_mul_of_pos_right (b^k) hm
  have hn' := Nat.le_mul_of_pos_right (b^k) hn
  have start : b^k*m%2 = b^k*n%2 := by
    apply parity hc (by unfold k at *; omega) (by unfold k at *; omega)
    intro i hi
    rw [reads,reads,M.aligned_blocks hb hm hn eq (by unfold k at *; omega : i < b^k)]
  have pow : b^k%2 = 1 := by rw [Nat.pow_mod,odd,Nat.one_pow]
  simpa only [Nat.mul_mod (b^k),pow,Nat.one_mul,Nat.mod_mod] using start

/-- A two-state parity quotient on all states reached by positive
integers. An unused state can be assigned either label. -/
theorem parity_quotient :
    ∃ label : Fin N → Nat, (∀ q, label q < 2) ∧
      (∀ x, 0 < x → label (M.state x) = x%2) ∧
      ∀ x, 0 < x → ∀ t : Fin b,
        label (M.step (M.state x) t) = (label (M.state x)+t.val)%2 := by
  classical
  let label := fun q => if ∃ x, 0 < x ∧ M.state x = q ∧ x%2 = 1 then 1 else 0
  have part (x : Nat) (pos : 0 < x) : label (M.state x) = x%2 := by
    unfold label
    split
    · rename_i h
      obtain ⟨n,hn,he,no⟩ := h
      exact no.symm.trans (state_parity M hb odd reads hc hn pos he)
    · rename_i no
      have bad : x%2 ≠ 1 := fun e => no ⟨x,pos,rfl,e⟩
      omega
  refine ⟨label,fun q => by unfold label; split <;> decide,part,?_⟩
  intro x hx t
  rw [← M.update _ hx t,part _ (Nat.add_pos_left (Nat.mul_pos (by omega) hx) _),
    part x hx,Nat.add_mod (b*x),Nat.mul_mod b,odd,Nat.one_mul]
  simp only [Nat.mod_add_mod,Nat.add_mod_mod]

/-- Even an arbitrarily long common suffix cannot identify these
two states. This rules out a synchronizing word in an odd base. -/
theorem separate_suffix (hm : 0 < m) (hn : 0 < n) (hne : m%2 ≠ n%2) (k i : Nat) :
    M.state (b^k*m+i) ≠ M.state (b^k*n+i) := by
  intro eq
  have hp : 0 < b^k := Nat.pow_pos (by omega)
  have same := state_parity M hb odd reads hc
    (Nat.add_pos_left (Nat.mul_pos hp hm) _) (Nat.add_pos_left (Nat.mul_pos hp hn) _) eq
  have pow : b^k%2 = 1 := by rw [Nat.pow_mod,odd,Nat.one_pow]
  rw [Nat.add_mod (b^k*m), Nat.add_mod (b^k*n),Nat.mul_mod (b^k) m,
    Nat.mul_mod (b^k) n,pow,Nat.one_mul,Nat.one_mul] at same
  omega

end Digits
end IMark.Long.Twin23
