import IMark.Research.OddOrderClosed
import IMark.Research.OddOrderProjection
import IMark.Research.Sparse

/-!
# Permanent failure for steps A and 65A

The scaled odd rows 51, 33 and 39 modulo 66 form a closed set.
The first is zero from 117 on. The other two are never zero.
The third of an odd multiple of 33 cannot be zero, so the all-zero
history is permanently wrong along that progression at arbitrarily
late restarts. Here A is any positive odd power of three.
-/

namespace IMark.Long.OddOrder.SixtyFive
open ThirdOrbit
variable {A j n d : Nat}

abbrev high (n : Nat) := n%66=51 ∧ 117 ≤ n
abbrev low (n : Nat) := n%66=33 ∨ n%66=39

theorem closed : Closed 1 65 429 high low := by
  constructor
  · intro n late hit
    unfold high at hit
    unfold high low
    omega
  intro n late hit
  unfold low at hit
  unfold low high
  omega

private def bits := 0x38a2aa28e38e2aa28e38a2aa38e38a28e28aa8a28e38e38a38e38aa8e28a38aa8e28e38aa8a28e28e38a2aa28e38a38e38e38a2aa38aa8e28a38e38a2aa38e28e28e28aa8e28e38e38a38e38aa8a2aa28aa8e28e38aa8a28e38e38a2aa28e38a38e28e38a2aa38aa8a2aa28e38a2aa28e38e28e28aa8a28e38e38a28e28aa8e2aa38aa8a28e38aa8e28e38e38a28e38e38a38e28e38a28e28aa8e28e38e38a28e3

private theorem first (n : Nat) (small : n < 429) : Labels 3 1 65 high low n := by
  have known := Sparse.base_sound (u := 3) (v := 195) (n := 1287) (x := bits)
    (by decide) (by decide) (by decide +kernel)
  have eq : bits.testBit (3*n) = true ↔ Z 3 1 65 n := by
    simpa [Z] using known (3*n) (by change 3*n < 1287; omega)
  have ok : ∀ i : Fin 429, (high i.val → bits.testBit (3*i.val) = true) ∧
      (low i.val → bits.testBit (3*i.val) = false) := by decide +kernel
  have q := ok ⟨n,small⟩
  exact ⟨fun z => eq.mp (q.1 z),fun l z => by
    have r : bits.testBit (3*n) = false := q.2 l
    exact Bool.false_ne_true (r.symm.trans (eq.mpr z))⟩

theorem labels (g : Pair A 1 65 j) (n : Nat) : Labels A 1 65 high low n := by
  have p : Pair 3 1 65 0 := by constructor <;> decide
  have q := closed.sound p p.prior_one (by decide) first n
  unfold Labels at q ⊢
  rwa [g.project]

theorem free (g : Pair A 1 65 j) : FreeTail (A*1) (A*65) := by
  apply g.of_low g.prior_one (b := 33) (by decide) (by decide)
  intro i
  refine ⟨(labels g _).2 (by unfold low;omega),?_⟩
  by_cases unit : 3 ∣ (33+i*(1+65))/3
  · exact (labels g _).2 (by unfold low; omega)
  exact g.no_unit g.prior_one (by omega) (by omega) unit

theorem permanent (odd : ¬2 ∣ j) : Permanent (3^j) (3^j*65) := by
  cases j with
  | zero => omega
  | succ j =>
    have p : Pair (3^(j+1)) 1 65 j :=
      ⟨rfl,by omega,by decide,by decide,by decide,by decide,by decide,by decide⟩
    simpa using (free p).permanent p.same.pos p.same.lt

theorem scaled (odd : ¬2 ∣ j) (unit : Nat.gcd d 6 = 1) :
    Permanent (d*3^j) (d*(3^j*65)) := by
  cases j with
  | zero => omega
  | succ j =>
    have p : Pair (3^(j+1)) 1 65 j :=
      ⟨rfl,by omega,by decide,by decide,by decide,by decide,by decide,by decide⟩
    have hd : 0 < d := by
      by_cases e : d=0
      · rw [e] at unit
        contradiction
      omega
    simpa using ((free p).scale unit).permanent (Nat.mul_pos hd p.same.pos)
      (Nat.mul_lt_mul_of_pos_left p.same.lt hd)

theorem failure (odd : ¬2 ∣ j) :
    ¬Rank.Pointwise (3^j) (3^j*65) ∧ ¬∃ c, PaperBound (3^j) (3^j*65) c := by
  have p := permanent odd
  have pos : 0 < 3^j := Nat.pow_pos (by decide)
  exact ⟨not_pointwise pos p,fun ⟨c,h⟩ => p.no_bound pos (by omega) c h⟩

end IMark.Long.OddOrder.SixtyFive
