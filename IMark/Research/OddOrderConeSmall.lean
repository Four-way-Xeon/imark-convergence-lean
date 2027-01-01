import IMark.Research.OddOrderPoint

/-!
# Initial heaps before either subtraction is legal

Each exact division reverses the outcome. When both are legal,
the two successors have the same outcome since both can move to
the common quotient by six.
-/

namespace IMark.Long.OddOrder.Cone
variable {A u v x y n j : Nat}

theorem direct (hu : 0<u) (hv : 0<v) (hn : 0<n) :
    value u v n = 0 ↔ (u ≤ n → value u v (n-u) ≠ 0) ∧
      (v ≤ n → value u v (n-v) ≠ 0) ∧
      (2 ∣ n → value u v (n/2) ≠ 0) ∧ (3 ∣ n → value u v (n/3) ≠ 0) := by
  rw [value_eq,mex_eq_zero_iff]
  by_cases a : u≤n <;> by_cases b : v≤n <;> by_cases c : 2 ∣ n <;> by_cases d : 3 ∣ n <;>
    simp [moves,IMark.moves,divisions,hu,hv,hn,a,b,c,d,eq_comm] <;> grind only

theorem small (lt : u<v) (hn : 0<n) (h : n<u) :
    value u v n = 0 ↔ (2 ∣ n → value u v (n/2) ≠ 0) ∧
      (3 ∣ n → value u v (n/3) ≠ 0) := by
  rw [direct (by omega) (by omega) hn]
  simp [show ¬u≤n by omega,show ¬v≤n by omega]

theorem flip (lt : u<v) (hn : 0<n) (h : n<u) :
    (2 ∣ n → (value u v n = 0 ↔ value u v (n/2) ≠ 0)) ∧
    (3 ∣ n → (value u v n = 0 ↔ value u v (n/3) ≠ 0)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have same (e : 2 ∣ n) (d : 3 ∣ n) :
        value u v (n/2) = 0 ↔ value u v (n/3) = 0 := by
      rw [(ih (n/2) (by omega) (by omega) (by omega)).2 (by omega),
        (ih (n/3) (by omega) (by omega) (by omega)).1 (by omega),
        show n/2/3=n/3/2 by omega]
    rw [small lt hn h]
    clear ih
    grind only

private theorem agree (lt : u<v) (lt' : x<y) (hn : 0<n) (h : n<u) (h' : n<x) :
    value u v n=0 ↔ value x y n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [small lt hn h,small lt' hn h']
    have a (e : 2 ∣ n) := ih (n/2) (by omega) (by omega) (by omega) (by omega)
    have b (d : 3 ∣ n) := ih (n/3) (by omega) (by omega) (by omega) (by omega)
    clear ih
    grind only

private theorem drop (lt : u<v) (hn : 0<n) (h : 3^j*n<u) (even : 2 ∣ j) :
    value u v (3^j*n)=0 ↔ value u v n=0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => simp
    | 1 => omega
    | i+2 =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 3 (3^i)] at h ⊢
      have p := Nat.mul_pos (Nat.pow_pos (n:=i) (by decide : 0<3)) hn
      rw [(flip lt (by omega) h).2 (by omega),Nat.mul_div_cancel_left _ (by decide : 0<3)]
      have step := (flip lt (n:=3*(3^i*n)) (by omega) (by omega)).2 (by omega)
      rw [Nat.mul_div_cancel_left _ (by decide : 0<3)] at step
      have next := ih i (by omega) (by omega) (by omega)
      clear ih
      grind only

theorem initial (lt : u<v) (hn : 0<n) (h : n<u) (even : 2 ∣ j) :
    value (3^j*u) (3^j*v) (3^j*n)=0 ↔ value u v n=0 := by
  have hp : 0<3^j := Nat.pow_pos (by decide)
  have b := Nat.mul_lt_mul_of_pos_left lt hp
  have l := Nat.mul_lt_mul_of_pos_left h hp
  have p := Nat.le_mul_of_pos_left n hp
  exact (drop b hn l even).trans (agree b lt hn (by omega) h)

end IMark.Long.OddOrder.Cone
