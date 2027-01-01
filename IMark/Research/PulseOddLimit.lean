import IMark.Research.PulseOddProof
import IMark.Extremes

/-!
# Quantitative obstructions to periods of the selected bits

For a period 2^a*b of the first sample sequence, the full game
has a bound of 180*b+516. The certified lower bound rules out
every b below 20522, independently of a. The divisibility conditions
give the stated thresholds for the odd part and for both periods.
No periodicity hypothesis is needed for the local reset itself.
-/

namespace IMark.Long.Pulse.Left

open Rank

variable {a b n C d : Nat} {p : Nat → Bool}

/-- A purely positive test on the sample sequence. -/
def Regular (C : Nat) := ∀ A, 0 < A → ∃ n, A ≤ n ∧ n < A+C ∧ Signals n

theorem Signals.reset (h : Signals n) (hp : Tracks 1 4 a (block 1 4 0) p)
    (start : a+4 ≤ 180*n-39) :
    frame 1 p (180*n-19) = pack false true false false := by
  obtain ⟨x,y,z,w⟩ := OddCheck.sound OddCheck.trialChecked hp start h
  rw [frame,ite_eq_left (by decide : 1 = 1),x,
    show 180*n-19+1 = 180*n-18 by omega,y,show 180*n-19+2 = 180*n-17 by omega,z,
    show 180*n-19+3 = 180*n-16 by omega,w]

theorem Regular.sync (h : Regular C) : Sync 1 4 (180*C+23) (block 1 4 0) := by
  intro a p q hp hq m hm
  obtain ⟨n,lo,hi,ok⟩ := h ((a+222)/180) (by omega)
  have eq := (ok.reset hp (by omega)).trans (ok.reset hq (by omega)).symm
  exact same_of_frame (.inl ⟨rfl,rfl⟩) hp hq (by omega) (Nat.le_refl _) eq m (by omega)

theorem Regular.uniform (h : Regular C) : PaperBound 1 4 (180*C+516) :=
  bound_of_zero14_tight h.sync

theorem Full.regular (h : Full (2*b)) (hb : 0 < b) : Regular b := by
  intro A ha
  let k := (A-1)/b+1
  have eq := Nat.mod_add_div (A-1) b
  have lt := Nat.mod_lt (A-1) hb
  have gap : A ≤ b*k ∧ b*k < A+b := by unfold k; rw [Nat.mul_succ]; omega
  refine ⟨b*k,gap.1,gap.2,?_⟩
  intro s hs
  have pos : 0 < s := by simp [scales] at hs; omega
  rw [show 2*s*(b*k) = 2*b*(s*k) by ac_rfl]
  exact h _ (Nat.mul_pos pos (Nat.succ_pos _))

theorem Line.explicit (h : Line d) (hd : 0 < d) : PaperBound 1 4 (180*d+516) :=
  ((h.full hd).regular hd).uniform

theorem Full.explicit (h : Full d) (hd : 0 < d) : PaperBound 1 4 (180*d+516) := by
  have twice : Full (2*d) := by
    intro m hm
    rw [show 2*d*m = d*(2*m) by ac_rfl]
    exact h _ (by omega)
  exact (twice.regular hd).uniform

theorem odd_budget (h : Pure 1 (2^a*b)) (hb : 0 < b) : PaperBound 1 4 (180*b+516) :=
  ((odd_part h hb).regular hb).uniform

theorem Regular.lower (h : Regular C) : 20522 ≤ C := by
  have := Stars.necessary14 h.uniform
  omega

private theorem remove_two (tri : 27 ∣ 2^a*b) : 27 ∣ b := by
  induction a with
  | zero => simpa using tri
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at tri
    exact ih (by omega)

theorem restrictions (h : Pure 1 (2^a*b)) (hb : 0 < b) (odd : ¬ 2 ∣ b) :
    27 ∣ b ∧ 20547 ≤ b ∧ 5 ≤ a := by
  have div : 864 ∣ 2^a*b := Modular.pure_divisor (.inl rfl) h
  have tri := remove_two (a := a) (b := b) (by omega)
  have low := ((odd_part h hb).regular hb).lower
  refine ⟨tri,by omega,?_⟩
  by_cases high : 5 ≤ a
  · exact high
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with
    rfl|rfl|rfl|rfl|rfl <;> simp at div <;> omega

private theorem split_two (hd : 0 < d) : ∃ a b : Nat, 0 < b ∧ ¬ 2 ∣ b ∧ d = 2^a*b := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases even : 2 ∣ d
    · obtain ⟨a,b,hb,o,e⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨a+1,b,hb,o,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← e]
      omega
    exact ⟨0,d,hd,even,by simp⟩

theorem minimum14 (h : Pure 1 d) (hd : 0 < d) : 657504 ≤ d := by
  obtain ⟨a,b,hb,o,rfl⟩ := split_two hd
  obtain ⟨_,low,big⟩ := restrictions h hb o
  have pow : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) big
  exact Nat.mul_le_mul pow low

theorem minimum23 (h : Pure 2 d) (hd : 0 < d) : 11016 ≤ d := by
  have div : 216 ∣ d := Modular.pure_divisor (.inr rfl) h
  have b := Stars.necessary23 (h.uniform (.inr ⟨rfl,rfl⟩) hd)
  change 3926109 ≤ 360*d+689 at b
  omega

theorem small_period {u v N : Nat} (g : Star u v) (h : Tail u d N)
    (small : d < if u = 1 then 657504 else 11016) :
    (¬ ∃ c, PaperBound u v c) ∧ ¬ Pointwise u v ∧ ∀ n, N ≤ n → ¬ ScaleChange.Rare u n := by
  apply (h.decision g).resolve_left
  intro yes
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Nat.not_lt_of_ge (minimum14 yes.2.1 h.pos) small
  exact Nat.not_lt_of_ge (minimum23 yes.2.1 h.pos) small

end IMark.Long.Pulse.Left
