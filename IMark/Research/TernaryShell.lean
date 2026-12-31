import IMark.Research.TernaryStars

/-!
# Simultaneous visits to every cell from each sufficiently high shell

After multiplying by one of a bounded number of powers of two, points
in every sufficiently high shell visit the interior of every cell at
a prescribed ternary resolution. The starting threshold is common to
all cells. The multiplicative width of the shell is fixed independently
of the resolution and of the requested lower bound on the exponent.
-/

namespace IMark.Long.PebbleScale

open IMark.Ternary

/-- At resolution r, the cells have endpoints i and i+1 in units
of 3^(-r). A visit is strict at both ends. -/
def ShellDenseAt (P : Nat → Prop) (d U M : Nat) : Prop :=
  ∃ a b : Nat, 0 < a ∧ a < b ∧ ∀ r L : Nat, ∃ R : Nat,
    ∀ Y : Nat, R ≤ Y → ∀ i : Nat, a*3^r ≤ i → i+1 ≤ b*3^r →
      ∃ y u j : Nat, Y ≤ y ∧ y < M*Y ∧ P y ∧ u ≤ U ∧ L ≤ j ∧
        d*i*3^j < 2^u*y ∧ 2^u*y < d*(i+1)*3^j

/-- Some single choice of shell width works at every resolution. -/
def ShellDense (P : Nat → Prop) (d U : Nat) : Prop := ∃ M : Nat, ShellDenseAt P d U M

variable {P Q : Nat → Prop} {a b d U r i k v m z E B M : Nat}

/-- A hit in the middle third leaves room on both sides for the
transport error. All estimates are on the original integer scale. -/
private theorem middle (hd : 0 < d) (he : E < 3^k)
    (hl : (3*i+1)*3^k ≤ m) (hr : m ≤ (3*i+2)*3^k)
    (lo : 3^v*(d*m) ≤ z + 3^v*E) (hi : z ≤ 3^v*(d*m+E)) :
    d*i*3^(k+1+v) < z ∧ z < d*(i+1)*3^(k+1+v) := by
  have hpad := Nat.le_mul_of_pos_left (3^k) hd
  have left : d*(i*3^(k+1))+E < d*m := by
    rw [Nat.succ_mul, show 3*i*3^k = i*3^(k+1) by rw [Nat.pow_succ]; ac_rfl] at hl
    have h := Nat.mul_le_mul_left d hl
    rw [Nat.mul_add] at h
    omega
  have right : d*m+E < d*((i+1)*3^(k+1)) := by
    have h := Nat.mul_le_mul_left d hr
    rw [show (i+1)*3^(k+1) = (3*i+2)*3^k + 3^k by
      rw [← Nat.succ_mul, Nat.pow_succ, Nat.mul_comm (3^k) 3, ← Nat.mul_assoc,
        show (i+1)*3 = 3*i+2+1 by omega], Nat.mul_add]
    omega
  have fl := Nat.mul_lt_mul_of_pos_left left (Nat.pow_pos (n := v) (by decide : 0 < 3))
  have fr := Nat.mul_lt_mul_of_pos_left right (Nat.pow_pos (n := v) (by decide : 0 < 3))
  rw [Nat.mul_add] at fl
  rw [Nat.pow_add 3 (k+1) v]
  constructor
  · rw [show d*i*(3^(k+1)*3^v) = 3^v*(d*(i*3^(k+1))) by ac_rfl]
    omega
  · rw [show d*(i+1)*(3^(k+1)*3^v) = 3^v*(d*((i+1)*3^(k+1))) by ac_rfl]
    exact Nat.lt_of_le_of_lt hi fr

private theorem simultaneous {S : Nat → Nat → Prop}
    (visits : ∀ i : Nat, a ≤ i → i+1 ≤ b → ∃ R : Nat, ∀ Y, R ≤ Y → S Y i) :
    ∃ R : Nat, ∀ Y, R ≤ Y → ∀ i, a ≤ i → i+1 ≤ b → S Y i := by
  induction b with
  | zero => exact ⟨0,fun _ _ _ _ hi => by omega⟩
  | succ b ih =>
    obtain ⟨R,f⟩ := ih (fun i l h => visits i l (by omega))
    by_cases e : a ≤ b
    · obtain ⟨R',g⟩ := visits b e (by omega)
      refine ⟨max R R',?_⟩
      intro Y hY i hi hi'
      by_cases eq : i = b
      · exact eq.symm ▸ g Y (by omega)
      exact f Y (by omega) i hi (by omega)
    exact ⟨0,fun _ _ _ _ _ => by omega⟩

/-- Transport a full ternary interval of limits to simultaneous visits
on all high shells. The input predicate may first be dilated by d. -/
theorem shellDenseAt
    (up : ∀ x n : Nat, B ≤ x → x ≤ n → P x →
      ∃ y u v : Nat, n ≤ y ∧ y < M*n ∧ P y ∧ u ≤ U ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E)
    (hd : 0 < d) (scaled : ∀ m, Q m → P (d*m)) (inside : Interior Q) :
    ShellDenseAt P d U M := by
  obtain ⟨a,b,ha,hb,hit⟩ := inside
  refine ⟨a,b,ha,hb,?_⟩
  intro r L
  apply simultaneous
  intro i il ir
  obtain ⟨k,hk,m,hl,hr,p⟩ := hit (r+1) (3*i+1) (3*i+2)
    (by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega) (by omega)
    (by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega) (B+E+L)
  have large := Nat.lt_pow_self (a := 3) (n := k) (by decide)
  have size := Nat.le_mul_of_pos_left (3^k) (by omega : 0 < 3*i+1)
  have dm := Nat.le_mul_of_pos_left m hd
  refine ⟨d*m,?_⟩
  intro Y hY
  obtain ⟨y,u,v,lo,hi,py,hu,upper,lower⟩ := up (d*m) Y (by omega) hY (scaled m p)
  exact ⟨y,u,k+1+v,lo,hi,py,hu,by omega,middle hd (by omega) hl hr lower upper⟩

theorem shellDense
    (climb : ∃ B E M : Nat, ∀ x n : Nat, B ≤ x → x ≤ n → P x →
      ∃ y u v : Nat, n ≤ y ∧ y < M*n ∧ P y ∧ u ≤ U ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E)
    (hd : 0 < d) (scaled : ∀ m, Q m → P (d*m)) (inside : Interior Q) :
    ShellDense P d U := by
  obtain ⟨B,E,M,up⟩ := climb
  exact ⟨M,shellDenseAt up hd scaled inside⟩

/-- The explicit shell width from the forward estimate is preserved. -/
theorem shellDenseAt_centers {u v : Nat} (g : Rank.Star u v)
    (up : ∀ x n : Nat, B ≤ x → x ≤ n → P x →
      ∃ y w j : Nat, n ≤ y ∧ y < M*n ∧ P y ∧ w ≤ U ∧
        2^w*y ≤ 3^j*(x+E) ∧ 3^j*x ≤ 2^w*y + 3^j*E)
    (scaled : ∀ m, value u v (5*m) = 0 → P (5*m))
    (hp : Rank.Pointwise u v) : ShellDenseAt P 5 U M :=
  shellDenseAt up (by decide : 0 < 5) scaled ((Stars.pointwise_iff_interior g).mp hp)

/-- In the two starred games, pointwise convergence supplies the
required interval at the centres. -/
theorem shellDense_centers {u v : Nat} (g : Rank.Star u v)
    (climb : ∃ B E M : Nat, ∀ x n : Nat, B ≤ x → x ≤ n → P x →
      ∃ y w j : Nat, n ≤ y ∧ y < M*n ∧ P y ∧ w ≤ U ∧
        2^w*y ≤ 3^j*(x+E) ∧ 3^j*x ≤ 2^w*y + 3^j*E)
    (scaled : ∀ m, value u v (5*m) = 0 → P (5*m))
    (hp : Rank.Pointwise u v) : ShellDense P 5 U :=
  shellDense climb (by decide : 0 < 5) scaled ((Stars.pointwise_iff_interior g).mp hp)

end IMark.Long.PebbleScale
