import IMark.Research.RayExitLast

/-!
# The exact first index of the seven tail identities

An odd mirror at P obstructs the right rule at 3P. An even event at P
obstructs the triple rule at the index (3P+6)/5. Both obstructions
are sharp, including the parity test in the latter case.
-/

namespace IMark.Long.Rank.Phase14.Exit

open Tail SparseWaves

variable {P n b : Nat}

def start (P : Nat) := if P%10=7 then 3*P/5+1 else (3*P+6)/5+1

private theorem start_le (h : Last P) :
    start P ≤ n ↔ 3*P < 5*n ∧ (P%30=28 → 3*P+6 < 5*n) := by
  have := h.shape
  unfold start
  split <;> omega

private theorem triple (h : Last P) (lo : start P ≤ n) :
    event n ↔ 3 ∣ n ∧ event (n/3) := by
  have big := h.large
  have res := h.shape
  rw [start_le h] at lo
  rw [←h.clear.event_label (by omega)]
  constructor
  · intro e
    have d := h.clear.dvd (by omega : P < 5*n-10) e
    refine ⟨d,?_⟩
    have c : Label (n/3) := label_step.mp (by rwa [Nat.mul_div_cancel' d])
    exact ((h.clear.label (by omega : P < 15*(n/3)-10)).mp c).2
  rintro ⟨d,e⟩
  have odd : ¬2 ∣ n/3 := by
    intro even
    exact h.clear.odd (by omega : P < 5*(n/3)-2) e even
  have c := (h.clear.label (by omega : P < 15*(n/3)-10)).mpr ⟨odd,e⟩
  have t := label_step.mpr c
  rwa [Nat.mul_div_cancel' d] at t

private theorem left_ok (h : Last P) (lo : start P ≤ n) :
    left n ↔ ¬event n ∧ ¬event (n+1) := by
  have big := h.large
  have res := h.shape
  rw [start_le h] at lo
  have eq := h.clear.exact (by omega) (by omega : 3*P < 5*n-1)
  simp only [Ideal,Four.hit,show (5*n-1)%5=4 by omega] at eq
  simp at eq
  rw [h.clear.centre (by omega) (by omega : P < 5*n-1+1-2),
      h.clear.centre (by omega) (by omega : P < 5*n-1+6-2),
      show 5*n-1+1=5*n by omega,show 5*n-1+6=5*(n+1) by omega] at eq
  exact eq

private theorem right_ok (h : Last P) (lo : start P ≤ n) :
    right n ↔ ¬doubled n := by
  have big := h.large
  rw [start_le h] at lo
  have eq := h.clear.exact (by omega) (by omega : 3*P < 5*n+1)
  simp only [Ideal,Four.hit,show (5*n+1)%5=1 by omega] at eq
  simp at eq
  unfold doubled
  have same : Twice Centre (5*n+1+4) ↔ 2 ∣ n+1 ∧ event ((n+1)/2) := by
    unfold Twice
    by_cases d : 2 ∣ n+1
    · rw [and_iff_right d,and_iff_right (by omega : 2 ∣ 5*n+1+4),
        h.clear.centre (by omega) (by omega : P < (5*n+1+4)/2-2),
        show (5*n+1+4)/2=5*((n+1)/2) by omega]
      rfl
    simp [d,show ¬2 ∣ 5*n+1+4 by omega]
  rw [same] at eq
  exact eq

/-- The exact cutoff for the original seven-field law, measured
in block indices n, with centre 5*n. -/
theorem Last.law_iff (h : Last P) : Law b ↔ start P ≤ b := by
  have big := h.large
  have res := h.shape
  constructor
  · intro rule
    apply Nat.le_of_not_gt
    intro lt
    unfold start at lt
    rcases res with mirror | even
    · rw [ite_eq_left mirror] at lt
      have m := (rule.right_rule (3*P/5) (by omega)).mpr
        (by unfold doubled; intro e; omega)
      unfold right at m
      rw [show 5*(3*P/5)+1=3*P by omega] at m
      exact h.endpoints.2.2 m
    rw [ite_eq_right (by omega : P%10≠7)] at lt
    let k := (3*P+6)/5
    have e : event (k/3) := by
      unfold event k
      rw [show 5*((3*P+6)/5/3)-2=P by omega]
      exact h.hit.1
    have t := (rule.triple k (by unfold k; omega)).mpr ⟨by unfold k; omega,e⟩
    exact h.clear.odd (by unfold k; omega) t (by unfold k; omega)
  intro lo
  have cut : 3*P < 5*b := ((start_le h).mp lo).1
  refine ⟨by omega,fun n hn => h.clear.off (by omega) (by omega),
    fun n hn => h.clear.off (by omega) (by omega),fun _ _ => h.clear.odd (by omega),
    fun _ hn => triple h (by omega),fun _ hn => left_ok h (by omega),
    fun _ hn => right_ok h (by omega)⟩

/-- The two kinds of boundary are distinguishable from the
least index alone. Each linear identity also recovers P. -/
theorem Last.start_shape (h : Last P) :
    (P%10=7 ∧ 5*start P=3*P+4 ∧ start P%6=5) ∨
    (P%30=28 ∧ 5*start P=3*P+11 ∧ start P%18=1) := by
  have := h.shape
  unfold start
  split <;> omega

end IMark.Long.Rank.Phase14.Exit
