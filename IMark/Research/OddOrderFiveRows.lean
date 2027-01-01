import IMark.Research.OddOrderCone

/-!
# The reduced steps 5 and 25

On the odd multiples of three, the residues ±1 modulo five
are never zeros. The residues ±2 are zeros after a short prefix.
For the even indices prime to three the pattern eventually reverses.
-/

namespace IMark.Long.OddOrder.Five
open Tracks
variable {n : Nat}

abbrev high (n : Nat) := n%6=3 ∧ (n%5=2 ∨ n%5=3) ∧ 30≤n
abbrev low (n : Nat) := n%6=3 ∧ (n%5=1 ∨ n%5=4)

theorem pair : Pair 3 5 25 0 := by constructor <;> decide

theorem prior : Prior 3 5 25 90 := by
  intro n l e
  rw [Nat.mul_div_cancel_left _ (by decide : 0<3)]
  exact ThirdTail.parity (Cone.shape pair (by decide)) l e

theorem closed : Closed 5 25 345 high low := by
  constructor
  · intro n l h
    unfold high at h
    unfold high low
    omega
  intro n l h
  unfold low at h
  unfold high low
  omega

private def bits := 0x38e38a38ea8a2ae28a38a38e28a28a3aa38ab8a28a28eb8a28a38ea8a2ae28a28a3ae28a28a3aa38ab8a28a28eb8a28a28ea8a2ae38a28e3ae28a28a3aa28ab8a28a28eb8e28a38ea8a2ae28a28a3ae38a28a3aa28ab8a28a38eb8a28a38ea8e2ae38a28a38e38e28a3aa38ab8a28e28e28a38a28ea8a28628e28e38e38e2822af3

private theorem first (n : Nat) (small : n < 345) : Labels 3 5 25 high low n := by
  have known := Sparse.base_sound (u:=15) (v:=75) (n:=1035) (x:=bits)
    (by decide) (by decide) (by decide +kernel)
  have eq : bits.testBit (3*n) = true ↔ Z 3 5 25 n := by
    simpa [Z] using known (3*n) (by change 3*n < 1035;omega)
  have ok : ∀ i : Fin 345, (high i.val → bits.testBit (3*i.val) = true) ∧
      (low i.val → bits.testBit (3*i.val) = false) := by decide +kernel
  have q := ok ⟨n,small⟩
  exact ⟨fun z => eq.mp (q.1 z),fun l z => by
    have r : bits.testBit (3*n) = false := q.2 l
    exact Bool.false_ne_true (r.symm.trans (eq.mpr z))⟩

theorem labels (n : Nat) : Labels 3 5 25 high low n :=
  closed.sound pair prior (by decide) first n

private theorem nonzero (l : 120≤n) (even : 2 ∣ n) (unit : ¬3 ∣ n)
    (r : n%5=2 ∨ n%5=3) : ¬Z 3 5 25 n := by
  intro z
  by_cases a : 3 ∣ n-5
  · exact pair.avoids (.inl rfl) (by omega) z ((labels _).1 (by unfold high;omega))
  exact pair.avoids (.inr rfl) (by omega) z ((labels _).1 (by unfold high;omega))

private theorem small_class (l : 90≤n) (odd : ¬2 ∣ n)
    (r : n%5=1 ∨ n%5=4) : ¬Z 3 5 25 n := by
  by_cases a : 3 ∣ n
  · exact (labels _).2 (by unfold low;omega)
  exact pair.no_unit prior l odd a

theorem unit_zero (l : 240≤n) (even : 2 ∣ n) (unit : ¬3 ∣ n)
    (r : n%5=1 ∨ n%5=4) : Z 3 5 25 n := by
  have half : ¬Z 3 5 25 (n/2) := by
    by_cases e : 2 ∣ n/2
    · exact nonzero (by omega) e (by omega) (by omega)
    exact pair.no_unit prior (by omega) e (by omega)
  apply (pair.update prior (real_follows pair.same.pos pair.same.lt 0)
    (by omega) (by omega)).mpr
  exact ⟨small_class (by omega) (by omega) (by omega),
    small_class (by omega) (by omega) (by omega),fun _ => half,
    fun d => (unit d).elim,fun _ => even⟩

end IMark.Long.OddOrder.Five
