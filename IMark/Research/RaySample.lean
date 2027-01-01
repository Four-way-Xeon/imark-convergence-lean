import Std

/-!
# Reading a finite catalogue from one factor-three interval

An event at index n is inherited in both directions on the relevant
part of a ternary ray. The upper and lower thresholds differ by a
factor of three. The half-open interval [H,3H) therefore contains
exactly one representative of each sufficiently persistent ray.
-/

namespace IMark.Long.SparseWaves.Sample

variable {P : Nat → Prop} {H n r j m t : Nat}

structure Law (P : Nat → Prop) (H : Nat) : Prop where
  pos : 0 < H
  up : ∀ n, H ≤ n → P n → P (3*n)
  down : ∀ n, 3*H ≤ n → P n → 3 ∣ n ∧ P (n/3)

def Seen (P : Nat → Prop) (H r : Nat) :=
  ¬ 3 ∣ r ∧ ∃ j, j < 3*H ∧ H ≤ 3^j*r ∧ 3^j*r < 3*H ∧ P (3^j*r)

/-- Both the label r and the exponent j range over explicit finite sets. -/
def Fits (P : Nat → Prop) (H m : Nat) :=
  ∀ r, r < 3*H → Seen P H r → r ≤ m

theorem Seen.small (e : Seen P H r) : r < 3*H := by
  obtain ⟨_,j,_,_,upper,_⟩ := e
  exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) upper

theorem Fits.bound (q : Fits P H m) (r : Nat) (p : Seen P H r) : r ≤ m :=
  q r p.small p

theorem Seen.unique {k : Nat} (a : H ≤ 3^j*r) (b : 3^j*r < 3*H)
    (c : H ≤ 3^k*r) (d : 3^k*r < 3*H) : j=k := by
  by_cases lo : j < k
  · have := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 3) lo)
    rw [Nat.pow_succ',Nat.mul_assoc] at this
    omega
  by_cases hi : k < j
  · have := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 3) hi)
    rw [Nat.pow_succ',Nat.mul_assoc] at this
    omega
  omega

private theorem Law.forward (h : Law P H) (lo : H ≤ n) (p : P n) (k : Nat) :
    P (3^k*n) := by
  induction k with
  | zero => simpa using p
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact h.up _ (Nat.le_trans lo (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))) ih

private theorem Law.backward (h : Law P H) (d : ¬3 ∣ r)
    (lo : H ≤ 3^j*r) (p : P (3^j*r)) : Seen P H r := by
  induction j with
  | zero =>
    by_cases large : 3*H ≤ 3^0*r
    · exact False.elim (d (by simpa using (h.down _ large p).1))
    exact ⟨d,0,by have := h.pos; omega,lo,by omega,p⟩
  | succ j ih =>
    by_cases large : 3*H ≤ 3^(j+1)*r
    · have u := (h.down _ large p).2
      rw [Nat.pow_succ',Nat.mul_assoc] at large u
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at u
      exact ih (by omega) u
    have := Nat.lt_pow_self (n := j+1) (by decide : 1 < 3)
    have := Nat.le_mul_of_pos_right (3^(j+1)) (by omega : 0 < r)
    exact ⟨d,j+1,by omega,lo,by omega,p⟩

theorem Law.read (h : Law P H) (late : H ≤ t) (r : Nat) :
    Seen P H r ↔ ¬ 3 ∣ r ∧ ∃ j, t ≤ 3^j*r ∧ P (3^j*r) := by
  constructor
  · rintro ⟨d,j,_,lo,_,p⟩
    have f := h.forward lo p t
    have b := Nat.le_mul_of_pos_right (3^t) (Nat.lt_of_lt_of_le h.pos lo)
    have := Nat.lt_pow_self (n := t) (by decide : 1 < 3)
    rw [← Nat.mul_assoc,← Nat.pow_add] at f b
    exact ⟨d,t+j,by omega,f⟩
  · rintro ⟨d,j,lo,p⟩
    exact h.backward d (Nat.le_trans late lo) p

end IMark.Long.SparseWaves.Sample
