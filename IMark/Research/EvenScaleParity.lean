import IMark.Research.SumSix

/-!
# Two parity seeds on odd heaps at an even scale

Suppose both subtractions are odd multiples of one even number k.
The parity of the quotient by k flips on both subtraction edges.
On the odd heaps division by two is never available. Distinct
subtraction residues modulo three ensure that one predecessor also
avoids division by three. The two complementary seeds then disagree
at every odd nonmultiple of three, starting with their initial window.
-/

namespace IMark.Long.EvenScaleParity

open Tracks

variable {u v k a b n r : Nat}

def trace (u v k a r n : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a+v ≤ n then
    mex (trace u v k a r (n-v) :: trace u v k a r (n-u) :: divValues u v n)
  else if n/k%2 = r then 0 else 1
termination_by n

theorem legal (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (k r : Nat) :
    Legal u v a (trace u v k a r) := by
  constructor
  · intro m hm
    rw [trace,ite_eq_left ⟨hu,hv,hm⟩]
  intro m hm ht
  rw [trace,ite_eq_right (by omega)]
  simp only [moves,ite_eq_left (show 0 < v ∧ v ≤ m by omega),List.length_cons]
  split <;> omega

private theorem flip (hk : 0 < k) (h : u%2 = 1) (hn : k*u ≤ n) :
    (n-k*u)/k%2 ≠ n/k%2 := by
  have : u ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm])
  rw [Nat.sub_mul_div]
  omega

theorem pattern (hu : 0 < u) (hv : u < v) (hk : 0 < k) (even : 2 ∣ k)
    (ou : u%2 = 1) (ov : v%2 = 1) (sep : (k*u)%3 ≠ (k*v)%3)
    (ha : k*v ≤ a) (hr : r < 2) (hn : a ≤ n) (odd : ¬ 2 ∣ n) :
    (n/k%2 ≠ r → trace (k*u) (k*v) k a r n ≠ 0) ∧
    (n/k%2 = r → ¬ 3 ∣ n → trace (k*u) (k*v) k a r n = 0) := by
  have pu := Nat.mul_pos hk hu
  have pv := Nat.mul_lt_mul_of_pos_left hv hk
  have eu := Nat.dvd_mul_right_of_dvd even u
  have ev := Nat.dvd_mul_right_of_dvd even v
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : a+k*v ≤ n
    · have f := (legal pu pv ha k r).1
      have wu := flip hk ou (show k*u ≤ n by omega)
      have wv := flip hk ov (show k*v ≤ n by omega)
      have lu := ih (n-k*u) (by omega) (by omega) (by omega)
      have lv := ih (n-k*v) (by omega) (by omega) (by omega)
      constructor
      · intro ne z
        have zz := (zero_iff f h).mp z
        by_cases d : 3 ∣ n-k*u
        · exact zz.1 (lv.2 (by omega) (by omega))
        exact zz.2.1 (lu.2 (by omega) d)
      intro eq nd
      exact (zero_iff f h).mpr ⟨lv.1 (by omega),lu.1 (by omega),
        fun g => by have := gate_dvd g; omega⟩
    rw [trace,ite_eq_right (by omega)]
    split <;> simp_all

/-- The disagreement recurs on every odd nonmultiple of three. -/
theorem separated (hu : 0 < u) (hv : u < v) (hk : 0 < k) (even : 2 ∣ k)
    (ou : u%2 = 1) (ov : v%2 = 1) (sep : (k*u)%3 ≠ (k*v)%3)
    (ha : k*v ≤ a) (hn : a ≤ n) (odd : ¬ 2 ∣ n) (third : ¬ 3 ∣ n) :
    ¬ (trace (k*u) (k*v) k a 0 n = 0 ↔ trace (k*u) (k*v) k a 1 n = 0) := by
  have x := pattern hu hv hk even ou ov sep ha (by decide : 0 < 2) hn odd
  have y := pattern hu hv hk even ou ov sep ha (by decide : 1 < 2) hn odd
  intro same
  by_cases e : n/k%2 = 0
  · exact y.1 (by omega) (same.mp (x.2 e third))
  exact x.1 e (same.mpr (y.2 (by omega) third))

/-- Distinct residues of the reduced steps suffice even if k itself
is a multiple of three. -/
theorem no_bound (hu : 0 < u) (hv : u < v) (hk : 0 < k) (even : 2 ∣ k)
    (ou : u%2 = 1) (ov : v%2 = 1) (sep : u%3 ≠ v%3) (c : Nat) :
    ¬ PaperBound (k*u) (k*v) c := by
  have pu := Nat.mul_pos hk hu
  have pv := Nat.mul_lt_mul_of_pos_left hv hk
  have eu := Nat.dvd_mul_right_of_dvd even u
  by_cases three : 3 ∣ k
  · have : 6 ∣ k := by omega
    exact SumSix.even_steps pu pv (Nat.dvd_add (Nat.dvd_mul_right_of_dvd this u)
      (Nat.dvd_mul_right_of_dvd this v)) eu c
  have diff : (k*u)%3 ≠ (k*v)%3 := by
    rw [Nat.mul_mod,Nat.mul_mod k v]
    have : k%3=1 ∨ k%3=2 := by omega
    rcases this with h|h <;> rw [h] <;> omega
  intro h
  let n := 6*(k*v+c)+1
  have he := h.tail pu pv (legal pu pv (Nat.le_refl _) k 0) (legal pu pv (Nat.le_refl _) k 1)
    (m := n) (by unfold n; omega)
  apply separated hu hv hk even ou ov diff (Nat.le_refl _) (n := n)
    (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
  rw [he]

end IMark.Long.EvenScaleParity
