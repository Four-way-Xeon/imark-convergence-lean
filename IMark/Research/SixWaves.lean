import IMark.Research.CongruenceTriple

/-!
# The odd multiples of three in i-Mark({3,15},{2,3})

Write Z(n) for a true zero at heap 3n. At an odd multiple of three,
a trajectory's zero bit copies its value six steps earlier, unless
the common exact third suppresses it or two common halves force it.
The formula holds for true play and for the all-one prediction after
its initialization.
-/

namespace IMark.Long.SixWaves

open Tracks

variable {n m t a : Nat} {f : Nat → Nat}

def Z (n : Nat) : Prop := value 3 15 (3*n) = 0
def Jump (n : Nat) : Prop := Z ((n-1)/2) ∧ Z ((n-5)/2)

def Plays (t : Nat) (f : Nat → Nat) : Prop :=
  (∀ n, t ≤ n → (f n = 0 ↔ f (n-1) ≠ 0 ∧ f (n-5) ≠ 0 ∧
    value 3 15 n ≠ 0 ∧ (2 ∣ n → ¬ Z (n/2)))) ∧
  ∀ n, ¬2 ∣ n → ¬3 ∣ n → f n ≠ 0

private theorem base (d : ¬3 ∣ n) : value 3 15 n = 0 ↔ ¬2 ∣ n :=
  Planes.Triple.parity (by decide) (by decide) (by decide) d

private theorem gates (pos : 0 < n) :
    0 ∉ divValues 3 15 (3*n) ↔ value 3 15 n ≠ 0 ∧ (2 ∣ n → ¬ Z (n/2)) := by
  constructor
  · intro free
    constructor
    · intro z
      exact free (List.mem_map.mpr ⟨n,mem_divisions.mpr
        ⟨3,by decide,by decide,by omega,by omega,by omega⟩,z⟩)
    intro even z
    exact free (List.mem_map.mpr ⟨3*(n/2),mem_divisions.mpr
      ⟨2,by decide,by decide,by omega,by omega,by omega⟩,z⟩)
  rintro ⟨no,half⟩ gate
  rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
  · exact half (by omega) (by unfold Z; rwa [show 3*(n/2) = 3*n/2 by omega])
  exact no (by rwa [show 3*n/3 = n by omega] at z)

theorem scaled_update {g : Nat → Nat} (hf : Follows 3 15 a g) (large : a+15 ≤ 3*n) :
    g (3*n) = 0 ↔ g (3*(n-1)) ≠ 0 ∧ g (3*(n-5)) ≠ 0 ∧
    value 3 15 n ≠ 0 ∧ (2 ∣ n → ¬ Z (n/2)) := by
  rw [zero_iff hf large,gates (by omega),
    show 3*n-15 = 3*(n-5) by omega,show 3*n-3 = 3*(n-1) by omega]
  exact and_left_comm

theorem real : Plays 5 (fun n => value 3 15 (3*n)) := by
  constructor
  · exact fun n h => scaled_update (n := n) (real_follows (by decide) (by decide) 0) (by omega)
  intro n odd unit z
  exact quotient_ne (.inr rfl) (by omega) z ((base unit).mpr odd)

theorem guess_one (ha : 15 ≤ a) (eq : a+15 = 3*t) :
    Plays t (fun n => guess 3 15 a 1 (3*n)) := by
  have h := (guess_legal (u := 3) (by decide) (by decide) ha (by decide : 1 ≤ 1)).1
  constructor
  · exact fun n l => scaled_update (n := n) h (by omega)
  intro n odd unit z
  by_cases updated : a+15 ≤ 3*n
  · exact ((scaled_update h updated).mp z).2.2.1 ((base unit).mpr odd)
  change guess 3 15 a 1 (3*n) = 0 at z
  rw [guess,ite_eq_right (by omega)] at z
  contradiction

theorem no_odd (odd : ¬2 ∣ n) (unit : ¬3 ∣ n) : ¬ Z n := real.2 n odd unit

theorem no_double (pos : 0 < n) (even : 2 ∣ n) (half : Z (n/2)) : ¬ Z n := by
  intro z
  exact quotient_ne (.inl rfl) (show 0 < 3*(n/2) by omega)
    (by rwa [show 2*(3*(n/2)) = 3*n by omega]) half

theorem even_unit (large : 5 ≤ m) (e : 2 ∣ m) (d : ¬3 ∣ m) :
    Z m ↔ ¬Z (m-1) ∧ ¬Z (m-5) ∧ ¬Z (m/2) := by
  have win : value 3 15 m ≠ 0 := fun z => (base d).mp z e
  unfold Z
  rw [real.1 m large]
  simp [win,e,Z]

theorem recurrence (h : Plays t f) (late : t+5 ≤ n) (large : 10 ≤ n)
    (row : n%6 = 3) :
    f n = 0 ↔ ¬ Z (n/3) ∧ (f (n-6) = 0 ∨ Jump n) := by
  have w₁ : value 3 15 (n-1) ≠ 0 := fun z => (base (by omega)).mp z (by omega)
  have w₅ : value 3 15 (n-5) ≠ 0 := fun z => (base (by omega)).mp z (by omega)
  have p₁ := h.2 (n-1-1) (by omega) (by omega)
  have p₅ := h.2 (n-5-5) (by omega) (by omega)
  have z : value 3 15 n = 0 ↔ Z (n/3) := by
    unfold Z
    rw [show 3*(n/3) = n by omega]
  rw [h.1 n (by omega)]
  simp only [ne_eq,h.1 (n-1) (by omega),h.1 (n-5) (by omega),
    show n-1-5 = n-6 by omega,show n-5-1 = n-6 by omega,z,Jump]
  have : 2 ∣ n-1 ∧ 2 ∣ n-5 ∧ ¬2 ∣ n := by omega
  grind

theorem true_step (large : 10 ≤ n) (row : n%6 = 3) :
    Z n ↔ ¬ Z (n/3) ∧ (Z (n-6) ∨ Jump n) :=
  recurrence real large large row

end IMark.Long.SixWaves
