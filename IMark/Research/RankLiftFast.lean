import IMark.Research.RankLiftWalk
import IMark.Research.RankLinear
import IMark.Research.RankExtreme

/-!
# A linear cutoff from the two-scale walk

The maximum argument bounds the centred walk by two past 729K,
where K = 3N+70 and N is the start of the band of valid phase tests.
Once both the half and the third satisfy this bound, the one-sided
test fixes the two offsets relative to one another. At any marked pair
with extreme phase, the five quotients n/d for d = 2, 3, 4, 6, 9
would then have the forbidden pattern certified in RankExtreme.

This gives a linear bound on the start of a guaranteed interval of
nonzero multiples of five. It does not give a constant settling time
independent of the initial heap.
-/

namespace IMark.Long.Rank.Phase

open Lift

variable {P : Nat → Prop} {u N M K m d : Nat} {mul bias : Int}

/-- 729 controls the third-scale contraction. The largest denominator
in the final six-row obstruction is nine. An isolated zero is detected
up to 35 positions to its left. -/
def fastBeginAt (N : Nat) : Nat := 6561*(3*N+70)+35

theorem fastBeginAt_eq (N : Nat) : fastBeginAt N = 19683*N+459305 := by
  unfold fastBeginAt
  omega

section Walk
variable [DecidablePred P]

private theorem laws (rules : Band P u mul bias N M)
    (hm : mul = 1 ∨ mul = 2)
    (hp : ∀ m, P m → value u (5-u) m = 0) (hM : fastBeginAt N ≤ M) :
    ∃ B : Int, Linear.Laws (fun n => walk P mul bias n - 5*B) (3*N+70) M 0 := by
  let K := 3*N+70
  let A := (combination P mul bias 2 K + 2)/5
  let B := (combination P mul bias 4 K + 2)/5
  let y := fun n => walk P mul bias n - 5*B
  have hl : Linear.Laws y K M (A-3*B) := by
    constructor
    · intro n hn hu
      have e := rules.offset hm hp 2 (Or.inl rfl) n hn hu
      change small (2*walk P mul bias n + 1*walk P mul bias (n/2) - 5*A) at e
      unfold small at e
      unfold y
      omega
    · intro n hn hu
      have e := rules.offset hm hp 4 (Or.inr rfl) n hn hu
      change small (2*walk P mul bias n + (-1)*walk P mul bias (n/3) - 5*B) at e
      unfold small at e
      unfold y
      omega
  unfold fastBeginAt at hM
  have bound := hl.two (by unfold K; omega)
  have room : 3*(1458*K+N+100)+42 ≤ M := by unfold K; omega
  have eq : A-3*B = 0 := by
    by_cases ha : 3*B < A
    · apply False.elim
      apply rules.halfplane_at hm B 7 (Or.inl rfl) (1458*K) room
      intro n hn hu
      change 1 ≤ y n ∧ y n ≤ 2
      have := bound n (by omega) hu
      have := bound (n/2) (by omega) (by omega)
      have := hl.half n (by omega) hu
      omega
    by_cases ha' : A < 3*B
    · apply False.elim
      apply rules.halfplane_at hm B 8 (Or.inr rfl) (1458*K) room
      intro n hn hu
      change -2 ≤ y n ∧ y n ≤ -1
      have := bound n (by omega) hu
      have := bound (n/2) (by omega) (by omega)
      have := hl.half n (by omega) hu
      omega
    omega
  exact ⟨B, eq ▸ hl⟩

end Walk

private theorem descendants {y : Nat → Int} (h : Linear.Laws y K M 0)
    (hl : 6561*K ≤ m) (hu : m ≤ M) (hs : y m = 2 ∨ y m = -2)
    (hd : Extreme.relevant d) :
    y (m/d) = if d = 2 ∨ d = 6 then -y m else y m := by
  have small := h.two (by omega)
  have := small (m/2) (by omega) (by omega)
  have := small (m/3) (by omega) (by omega)
  have := small (m/4) (by omega) (by omega)
  have := small (m/6) (by omega) (by omega)
  have := small (m/9) (by omega) (by omega)
  have p := h.half m (by omega) hu
  have q := h.third m (by omega) hu
  have r := h.half (m/2) (by omega) (by omega)
  have s := h.third (m/2) (by omega) (by omega)
  have t := h.third (m/3) (by omega) (by omega)
  rw [show m/2/2 = m/4 by omega] at r
  rw [show m/2/3 = m/6 by omega] at s
  rw [show m/3/3 = m/9 by omega] at t
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Nat.div_one, ite_eq_right (by decide : ¬(1 = 2 ∨ 1 = 6))]
  all_goals split <;> omega

private def flag (u : Nat) (y : Int) : Bool := decide ((u = 1 ∧ y = 2) ∨ (u = 2 ∧ y = -2))

private theorem read_residue {y : Int} {z : Nat}
    (game : (u = 2 ∧ mul = 1 ∧ bias = 2) ∨ (u = 1 ∧ mul = 2 ∧ bias = -2))
    (hs : y = 2 ∨ y = -2)
    (he : (mul*(z : Int)+bias)%5 = (if d = 2 ∨ d = 6 then -y else y)%5) :
    z%5 = Extreme.residue u (flag u y) d := by
  unfold Extreme.residue flag
  simp only [decide_eq_true_eq]
  rcases game with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    split at he <;> split <;> split <;> omega

section Walk
variable [DecidablePred P]

private theorem age_at (rules : Band P u mul bias N M)
    (hp : ∀ i, P i ↔ value u (5-u) i = 0 ∧ value u (5-u) (i-(3-u)) = 0)
    (hl : 6561*(3*N+70) ≤ m) (hu : m+1 ≤ M) (hit : P m)
    (hd : Extreme.relevant d) {b : Bool}
    (hr : last P (m/d)%5 = Extreme.residue u b d) :
    ∃ g, Extreme.Age u m b d g := by
  have hq : 20+N ≤ m/d := by rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hle := Nat.div_le_self m d
  obtain ⟨g,hg⟩ := rules.gap (m/d+1) (by omega) (by omega)
  have hg₁ := hg.pos
  have hg₂ := hg.le
  have eq := hg.last_eq (by omega)
  rw [Nat.add_sub_cancel] at eq
  rw [eq] at hr
  refine ⟨g-1, ?_, ?_, ?_, ?_⟩
  · unfold Extreme.choices
    split
    · rename_i he
      by_cases ha : 1 < g
      · exact False.elim (hg.clear 1 (Nat.le_refl _) ha (by simpa [he] using hit))
      omega
    omega
  · apply (hp _).mp
    rw [show m/d-(g-1) = m/d+1-g by omega]
    exact hg.hit
  · intro j hj h
    apply hg.clear (j+1) (by omega) (by omega)
    rw [show m/d+1-(j+1) = m/d-j by omega]
    exact (hp _).mpr h
  · rwa [show m/d-(g-1) = m/d+1-g by omega]

private theorem no_mark (rules : Band P u mul bias N M)
    (game : (u = 2 ∧ mul = 1 ∧ bias = 2) ∨ (u = 1 ∧ mul = 2 ∧ bias = -2))
    (hp : ∀ i, P i ↔ value u (5-u) i = 0 ∧ value u (5-u) (i-(3-u)) = 0)
    {B : Int} (h : Linear.Laws (fun n => walk P mul bias n - 5*B) (3*N+70) M 0)
    (hl : 6561*(3*N+70) ≤ m) (hu : m+1 ≤ M) (hit : P m)
    (hr : m%5 = 0 ∨ m%5 = 3-u) : False := by
  let y := fun n => walk P mul bias n - 5*B
  have hs : y m = 2 ∨ y m = -2 := by
    have hb := h.two (by omega) m (by omega) (by omega)
    have he := congruent (P := P) (mul := mul) (bias := bias) m
    rw [last_pair hit] at he
    unfold y
    rcases game with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega
  apply Extreme.impossible (u := u) (n := m) (b := flag u (y m)) (by omega) (by omega)
  intro d hd
  apply age_at rules hp hl hu hit hd
  apply read_residue game hs
  have he := descendants h hl (by omega) hs hd
  have hq := congruent (P := P) (mul := mul) (bias := bias) (m/d)
  unfold y
  omega

end Walk

/-- Sustained disagreement forces nonzero multiples of five after
a cutoff linear in the start of the phase tests. -/
theorem Band.no_five_fast (rules : Band P u mul bias N M)
    (game : (u = 2 ∧ mul = 1 ∧ bias = 2) ∨ (u = 1 ∧ mul = 2 ∧ bias = -2))
    (hp : ∀ m, P m ↔ value u (5-u) m = 0 ∧ value u (5-u) (m-(3-u)) = 0) :
    ∀ n, fastBeginAt N ≤ n → n+40 ≤ M → 5 ∣ n → value u (5-u) n ≠ 0 := by
  classical
  intro n hn hu hd hz
  have hm : mul = 1 ∨ mul = 2 := by omega
  obtain ⟨B,hB⟩ := laws rules hm (fun i hi => ((hp i).mp hi).1) (Nat.le_trans hn (by omega))
  unfold fastBeginAt at hn
  obtain ⟨i,hi,h₅,he⟩ := rules.isolated n (by omega) (by omega) hz
  rcases he with h | h
  · exact no_mark rules game hp hB (by omega) (by omega) h (by omega)
  · exact no_mark rules game hp hB (by omega) (by omega) h (by omega)

end IMark.Long.Rank.Phase
