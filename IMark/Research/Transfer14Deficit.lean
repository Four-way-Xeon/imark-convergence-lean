import IMark.Research.Transfer14Tail
import IMark.Research.Density

/-!
# Exact deficit in the nonconvergent branch

Each seed gives one exception index in every sufficiently late interval
[n,3n). It also gives a second missing zero through division by two.
Consequently the number of zeros in [5n−1,15n−1) is exactly 4n minus
twice the number of seeds, for every sufficiently large n.
-/

namespace IMark.Long.Rank.Phase14.Tail

open Density

variable {n b a k : Nat}

def hit (n : Nat) := mark 1 4 (5*n-2)
def echoHit (n : Nat) := if 2 ∣ n+1 then hit ((n+1)/2) else 0

/-- Local deficit in the five positions starting at 5n−1. -/
def deficit (n : Nat) := hit n + echoHit n

/-- Number of event seeds in [b,3b). -/
def seeds (b : Nat) := total hit b (2*b)

private theorem indicator (n : Nat) : hit n = 1 ↔ event n := mark_iff
private theorem indicator_zero (n : Nat) : hit n = 0 ↔ ¬ event n := by
  simp [hit, mark, event]

private theorem echo_zero (n : Nat) : echoHit n = 0 ↔ ¬ doubled n := by
  simp only [echoHit, doubled]
  split
  · rename_i h
    simp [h, indicator_zero]
  · rename_i h
    simp [h]

private theorem echo_one (n : Nat) : echoHit n = 1 ↔ doubled n := by
  simp only [echoHit, doubled]
  split
  · rename_i h
    simp [h, indicator]
  · rename_i h
    simp [h]

private theorem Law.event_mod (h : Law b) (hn : b ≤ n) (he : event n) : 3 ∣ n :=
  ((h.triple n hn).mp he).1

private theorem Law.doubled_mod (h : Law b) (hn : 2*b ≤ n) (he : doubled n) :
    n%3 = 2 := by
  have := h.event_mod (n := (n+1)/2) (by omega) he.2
  have := he.1
  omega

/-- The two kinds of deficit cannot occur in the same block. -/
theorem Law.deficit_le (h : Law b) (hn : 2*b ≤ n) : deficit n ≤ 1 := by
  unfold deficit
  by_cases hl : event n
  · have hd := h.event_mod (by omega) hl
    have he : ¬ doubled n := fun e => by have := h.doubled_mod hn e; omega
    rw [(indicator _).mpr hl, (echo_zero _).mpr he]; decide
  rw [(indicator_zero _).mpr hl]
  by_cases he : doubled n
  · rw [(echo_one _).mpr he]; decide
  · rw [(echo_zero _).mpr he]; decide

theorem Law.block_count (h : Law b) (hn : b ≤ n) :
    count 1 4 (5*n-1) 5 + deficit n = 2 := by
  have hp := h.pos
  have hz := h.center _ hn
  have hm := h.right_off _ hn
  have hl := h.left_rule _ hn
  have hr := h.right_rule _ hn
  have excl : event n → ¬event (n+1) := by
    intro he he'
    have := h.odd _ hn he
    have := h.odd _ (by omega) he'
    omega
  have ha : mark 1 4 (5*n-1) + hit n + hit (n+1) = 1 := by
    by_cases ha : left n
    · obtain ⟨h₀,h₁⟩ := hl.mp ha
      rw [mark_iff.mpr ha, (indicator_zero _).mpr h₀, (indicator_zero _).mpr h₁]
    · have h₀ : mark 1 4 (5*n-1) = 0 := by
        unfold left at ha
        simp [mark,ha]
      rw [h₀]
      by_cases he : event n
      · rw [(indicator _).mpr he, (indicator_zero _).mpr (excl he)]
      · have he' : event (n+1) := Classical.byContradiction fun e => ha (hl.mpr ⟨he,e⟩)
        rw [(indicator_zero _).mpr he, (indicator _).mpr he']
  have hb : mark 1 4 (5*n+1) + echoHit n = 1 := by
    by_cases he : doubled n
    · have h₀ : value 1 4 (5*n+1) ≠ 0 := fun z => hr.mp z he
      rw [(echo_one _).mpr he]
      simp [mark,h₀]
    · rw [mark_iff.mpr (hr.mpr he), (echo_zero _).mpr he]
  have hc : mark 1 4 (5*n) = 0 := by simp [mark,hz]
  have hd : mark 1 4 (5*n+2) = 0 := by unfold mirror at hm; simp [mark,hm]
  have hf : mark 1 4 (5*n+3) = hit (n+1) := by
    unfold hit
    rw [show 5*(n+1)-2 = 5*n+3 by omega]
  unfold count deficit
  simp only [total, Nat.add_zero, show 5*n-1+1 = 5*n by omega,
    show 5*n+1+1 = 5*n+2 from rfl, show 5*n+2+1 = 5*n+3 from rfl]
  omega

theorem Law.interval_count (h : Law b) (hn : b ≤ n) (k : Nat) :
    count 1 4 (5*n-1) (5*k) + total deficit n k = 2*k := by
  induction k generalizing n with
  | zero => simp [count, total]
  | succ k ih =>
    have hb := h.block_count hn
    have hp := h.pos
    have hi := ih (n := n+1) (by omega)
    unfold count at hb hi ⊢
    rw [Nat.mul_succ, Nat.add_comm (5*k), total_add,
      show total deficit n (k+1) = deficit n + total deficit (n+1) k from rfl,
      show 5*n-1+5 = 5*(n+1)-1 by omega]
    omega

private theorem Law.triple_hit (h : Law b) (hn : b ≤ n) : hit (3*n) = hit n := by
  by_cases he : event n
  · rw [(indicator _).mpr he, (indicator _).mpr ((h.mult hn).mpr he)]
  · rw [(indicator_zero _).mpr he, (indicator_zero _).mpr (mt (h.mult hn).mp he)]

private theorem Law.triple_echo (h : Law b) (hn : 2*b ≤ n) :
    echoHit (3*n+2) = echoHit n := by
  unfold echoHit
  by_cases he : 2 ∣ n+1
  · rw [ite_eq_left (by omega), ite_eq_left he, show (3*n+2+1)/2 = 3*((n+1)/2) by omega,
      h.triple_hit (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right he]

private theorem Law.hit_off (h : Law b) (hn : b ≤ n) (hd : ¬3 ∣ n) : hit n = 0 :=
  (indicator_zero _).mpr fun e => hd (h.event_mod hn e)

private theorem Law.echo_off (h : Law b) (hn : 2*b ≤ n) (hd : n%3 ≠ 2) : echoHit n = 0 :=
  (echo_zero _).mpr fun e => hd (h.doubled_mod hn e)

theorem Law.triple_deficit (h : Law b) (hn : 2*b ≤ n) :
    deficit (3*n) = hit n ∧ deficit (3*n+1) = 0 ∧ deficit (3*n+2) = echoHit n := by
  unfold deficit
  rw [h.triple_hit (by omega), h.triple_echo hn,
    h.echo_off (n := 3*n) (by omega) (by omega),
    h.hit_off (n := 3*n+1) (by omega) (by omega),
    h.echo_off (n := 3*n+1) (by omega) (by omega),
    h.hit_off (n := 3*n+2) (by omega) (by omega)]
  omega

private theorem invariant (f : Nat → Nat) (p : ∀ m, b ≤ m → total f (3*m) 3 = f m)
    (hn : b ≤ n) : total f n (2*n) = total f b (2*b) := by
  have step (m) (hm : b ≤ m) : total f (m+1) (2*(m+1)) = total f m (2*m) := by
    have eq := total_add f m (2*m) 3
    rw [show m+2*m = 3*m by omega, p m hm, show 2*m+3 = 2*(m+1)+1 by omega, total] at eq
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, step _ (by omega), ih]

theorem Law.seed_count (h : Law b) (hn : b ≤ n) : total hit n (2*n) = seeds b := by
  apply invariant hit _ hn
  intro m hm
  simp only [total, Nat.add_zero]
  rw [h.triple_hit hm, h.hit_off (n := 3*m+1) (by omega) (by omega),
    h.hit_off (n := 3*m+2) (by omega) (by omega)]
  omega

private theorem echo_pairs (n k : Nat) : total echoHit (2*n) (2*k) = total hit (n+1) k := by
  induction k generalizing n with
  | zero => simp [total]
  | succ k ih =>
    have hn : total echoHit (2*n) 2 = hit (n+1) := by
      simp only [total, echoHit, ite_eq_right (show ¬ 2 ∣ 2*n+1 by omega),
        ite_eq_left (show 2 ∣ 2*n+1+1 by omega), show (2*n+1+1)/2 = n+1 by omega]
      omega
    rw [Nat.mul_succ, Nat.add_comm (2*k), total_add, hn,
      show 2*n+2 = 2*(n+1) by omega, ih]
    rfl

private theorem total_deficit (n k : Nat) :
    total deficit n k = total hit n k + total echoHit n k := by
  induction k generalizing n with
  | zero => simp [total]
  | succ k ih =>
    simp only [total, ih, deficit]
    omega

theorem Law.deficit_count (h : Law b) (hn : 2*b ≤ n) :
    total deficit n (2*n) = 2*seeds b := by
  have eq (m) (hm : 2*b ≤ m) : total deficit (3*m) 3 = deficit m := by
    obtain ⟨h₁,h₂,h₃⟩ := h.triple_deficit hm
    simp only [total, h₁, h₂, h₃, Nat.add_zero, Nat.zero_add]
    rfl
  rw [invariant deficit eq hn, total_deficit, h.seed_count (by omega), echo_pairs]
  have he := slide hit b (2*b)
  rw [show b+2*b = 3*b by omega, h.triple_hit (Nat.le_refl b)] at he
  unfold seeds
  omega

private theorem positive_sum (f : Nat → Nat) {r : Nat} (hr : n ≤ r) (hu : r < n+k)
    (he : 0 < f r) : 0 < total f n k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases e : r = n
    · subst r; omega
    have := ih (n := n+1) (by omega) (by omega)
    omega

theorem Law.seeds_pos (h : Law b) : 0 < seeds b := by
  obtain ⟨r,hl,hr,he⟩ := h.nonempty
  exact positive_sum hit hl (by omega) (by rw [(indicator _).mpr he]; decide)

/-- One copy of the seed count comes from missing ordinary zeros,
and one more from their doubled images. -/
theorem Law.exact (h : Law b) (hn : 2*b ≤ n) :
    count 1 4 (5*n-1) (10*n) + 2*seeds b = 4*n := by
  have eq := h.interval_count (n := n) (by omega) (2*n)
  rw [h.deficit_count hn, show 5*(2*n) = 10*n by omega] at eq
  omega

/-- A single positive integer describes all sufficiently late
multiplicative windows in the nonconvergent branch. -/
theorem exact_of_failure (h : ¬ Pointwise 1 4) :
    ∃ r N : Nat, 0 < r ∧ ∀ n, N ≤ n → count 1 4 (5*n-1) (10*n) + 2*r = 4*n := by
  obtain ⟨b,hb⟩ := failure_iff.mp h
  exact ⟨seeds b,2*b,hb.seeds_pos,fun _ hn => hb.exact hn⟩

end IMark.Long.Rank.Phase14.Tail
