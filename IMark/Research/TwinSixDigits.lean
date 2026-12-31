import IMark.Research.TwinSix
import IMark.Research.ComplexityAutomatic

/-!
# Residue quotients of digit machines

Assuming a uniform bound, a machine recognizing the zero positions
must remember residues modulo each d dividing six with b² = 1 mod d.
This gives d = 3 in binary, d = 2 in ternary, and d = 6 in base five.
The condition survives arbitrary common suffixes. These are necessary
conditions on a putative automatic presentation.
-/

namespace IMark.Long.TwinSix

open Complexity Density

variable {u v b d c N m n : Nat} {f : Nat → Nat}

private theorem power (hd : 1 < d) (unit : b^2%d = 1) (k : Nat) : b^(2*k)%d = 1 := by
  rw [Nat.pow_mul,Nat.pow_mod,unit,Nat.one_pow,Nat.mod_eq_of_lt hd]

private theorem cancel_shift (hd : 1 < d) (x y i : Nat) (e : (x+i)%d = (y+i)%d) :
    x%d = y%d := by
  have h (x : Nat) : ((x+i)%d+(d-i%d))%d = x%d := by
    rw [Nat.add_mod x i, Nat.mod_add_mod, Nat.add_assoc]
    have hi := Nat.mod_lt i (by omega : 0 < d)
    rw [Nat.add_sub_of_le (by omega : i%d ≤ d),Nat.add_mod_right,Nat.mod_mod]
  rw [← h x,e,h]

variable (g : Row u v) (hc : PaperBound u v c) (M : DigitMachine b N f)
    (reads : ∀ n, value u v n = 0 ↔ f n = 0)
    (hb : 1 < b) (hd : 1 < d) (dvd : d ∣ 6) (unit : b^2%d = 1)

include g hc M reads hb hd dvd unit

theorem state_residue (hm : 0 < m) (hn : 0 < n) (eq : M.state m = M.state n) :
    m%d = n%d := by
  let k := 2*(c+200000)
  have width : k < b^k := Nat.lt_pow_self hb
  have hm' := Nat.le_mul_of_pos_right (b^k) hm
  have hn' := Nat.le_mul_of_pos_right (b^k) hn
  have start : b^k*m%6 = b^k*n%6 := by
    apply read_mod_six g hc (by unfold k at *; omega) (by unfold k at *; omega)
    intro i hi
    rw [reads,reads,M.aligned_blocks hb hm hn eq (by unfold k at *; omega : i < b^k)]
  have e := congrArg (fun x => x%d) start
  have pow : b^k%d = 1 := power hd unit _
  simp only [Nat.mod_mod_of_dvd _ dvd] at e
  simpa only [Nat.mul_mod (b^k),pow,Nat.one_mul,Nat.mod_mod] using e

/-- A well-defined residue on every state reached by positive prefixes. -/
theorem residue_quotient :
    ∃ label : Fin N → Nat, (∀ q, label q < d) ∧
      (∀ x, 0 < x → label (M.state x) = x%d) ∧
      ∀ x, 0 < x → ∀ t : Fin b,
        label (M.step (M.state x) t) = (b*label (M.state x)+t.val)%d := by
  classical
  let label := fun q =>
    if h : ∃ x, 0 < x ∧ M.state x = q then h.choose%d else 0
  have part (x : Nat) (pos : 0 < x) : label (M.state x) = x%d := by
    unfold label
    split
    · rename_i h
      exact state_residue g hc M reads hb hd dvd unit h.choose_spec.1 pos h.choose_spec.2
    · rename_i no
      exact (no ⟨x,pos,rfl⟩).elim
  refine ⟨label,?_,part,?_⟩
  · intro q
    unfold label
    split
    · exact Nat.mod_lt _ (by omega)
    · omega
  intro x hx t
  rw [← M.update _ hx t,part _ (Nat.add_pos_left (Nat.mul_pos (by omega) hx) _),
    part x hx,Nat.add_mod (b*x),Nat.add_mod (b*(x%d)),Nat.mul_mod_mod]

/-- Distinct residue classes cannot merge under a common suffix. -/
theorem separate_suffix (hm : 0 < m) (hn : 0 < n) (hne : m%d ≠ n%d) (k i : Nat) :
    M.state (b^k*m+i) ≠ M.state (b^k*n+i) := by
  intro eq
  have hp : 0 < b^k := Nat.pow_pos (by omega)
  have e := state_residue g hc M reads hb hd dvd unit
    (Nat.add_pos_left (Nat.mul_pos hp hm) _) (Nat.add_pos_left (Nat.mul_pos hp hn) _) eq
  have mult := congrArg (fun a => b^k*a%d) (cancel_shift hd _ _ _ e)
  simp only [Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.pow_add,← Nat.two_mul] at mult
  rw [Nat.mul_mod (b^(2*k)) m, Nat.mul_mod (b^(2*k)) n,power hd unit k,
    Nat.one_mul,Nat.one_mul,Nat.mod_mod,Nat.mod_mod] at mult
  exact hne mult

end IMark.Long.TwinSix
