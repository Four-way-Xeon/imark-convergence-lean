import IMark.Research.RayPrimeLayers
import IMark.Research.RaySixBases
import IMark.Research.SixWavesEven

/-!
# Digit classification for S={A,5A} with A a positive power of three

* A=3. The outcome word is automatic exactly in bases 6^k, k>0.
  Its full Grundy sequence is automatic in no integer base.
* A divisible by nine. Neither word is automatic in any integer base.

The even exponent games have an especially simple top row, alternating
along the powers of three on large odd arguments. The lower layer
forces powers of two instead. In the odd exponent games the top row
requires powers of six.
-/

namespace IMark.Long.SixWaves.Digits

open GrowthBad Complexity RayAutomatic Tracks

variable {b A j n : Nat}

theorem top_three (p : Square A j) : Alternates 3 2 7 (Scaled A) := by
  have unit (x : Nat) (h : 7 ≤ x) (d : ¬3 ∣ x) (o : ¬2 ∣ x) : Scaled A x :=
    (scaled_zero_iff p.pos (by omega)).mpr
      ⟨p.no_even (by omega) (by omega),p.no_even (by omega) (by omega),p.free o d⟩
  constructor
  · intro x y a c i k d e
    exact iff_of_true (unit x a i d) (unit y c k e)
  intro x h o
  have eq : A*(3*x)/3=A*x := by
    rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  rw [scaled_zero_iff p.pos (by omega)]
  constructor
  · rintro ⟨_,_,free⟩ z
    exact free (List.mem_map.mpr ⟨A*x,mem_divisions.mpr
      ⟨3,by decide,by decide,Nat.mul_pos p.pos (by omega),
       Nat.dvd_mul_right_of_dvd p.third _,eq⟩,z⟩)
  intro no
  refine ⟨p.no_even (by omega) (by omega),p.no_even (by omega) (by omega),?_⟩
  intro gate
  rcases gate_cases gate with ⟨d,_⟩|⟨_,z⟩
  · exact p.odds (by omega : ¬2 ∣ 3*x) d
  exact no (by unfold Scaled; rwa [eq] at z)

private theorem clash (two : ∃ k, b=2^k) (three : 3 ∣ b) : False := by
  obtain ⟨k,rfl⟩ := two
  exact power_unit (.inr rfl) (by decide : ¬3 ∣ 2) k three

private theorem factor (hb : 1 < b) (auto : SixPower b) : 3 ∣ b := by
  obtain ⟨k,rfl⟩ := auto
  cases k with
  | zero => rw [Nat.pow_zero] at hb;omega
  | succ k => rw [Nat.pow_succ'];exact Nat.dvd_mul_right_of_dvd (by decide : 3 ∣ 6) _

/-- Every top row gives a factor three in the digit base. -/
theorem top_factor (hb : 1 < b) (e : A=3^(j+1)) (a : Readable b (Scaled A)) : 3 ∣ b := by
  by_cases odd : 2 ∣ j
  · exact factor hb (necessary hb ⟨e,odd⟩ a)
  obtain ⟨k,rfl⟩ := (top_three ⟨e,odd⟩).base hb (.inr rfl) (.inl rfl) (by decide) a
  cases k with
  | zero => rw [Nat.pow_zero] at hb;omega
  | succ k => rw [Nat.pow_succ'];exact Nat.dvd_mul_right _ _

private theorem family (e : A=3^(j+1)) : ThirdTail.Cone A (5*A) := by
  by_cases odd : 2 ∣ j
  · exact (show Power A j from ⟨e,odd⟩).cone
  exact (show Square A j from ⟨e,odd⟩).cone

/-- For every exponent at least two, the actual win/loss word is
not recognizable in any integer base. -/
theorem higher (hb : 1 < b) (e : A=3^(j+1)) (positive : 0 < j) :
    ¬Readable b (fun n => value A (5*A) n=0) := by
  intro a
  have g := family e
  have du : 9 ∣ A := by rw [e];exact Nat.pow_dvd_pow 3 (show 2 ≤ j+1 by omega)
  have two := outcome_base g du (Nat.dvd_mul_left_of_dvd du _) hb a
  exact clash two (top_factor hb e (a.times g.pos))

/-- Complete classification for the full family. -/
theorem classification (hb : 1 < b) (e : A=3^(j+1)) :
    Automatic b (labels A (5*A)) ↔ j=0 ∧ SixPower b := by
  cases j with
  | zero =>
    rw [e,and_iff_right rfl]
    exact bases hb
  | succ j =>
    exact iff_of_false (fun h => higher hb e (by omega) (labels_readable h)) (by omega)

/-- Even two separate machines for the bits =0, =1 cannot share a base. -/
theorem bits (hb : 1 < b) (e : A=3^(j+1)) :
    ¬(Readable b (fun n => value A (5*A) n=0) ∧ Readable b (fun n => value A (5*A) n=1)) := by
  rintro ⟨a,c⟩
  have g := family e
  have two := (observe_two (f := id) g (by decide)).base hb (.inl rfl) (.inr rfl)
    (by decide) (c.times (by decide : 0 < 2))
  exact clash two (top_factor hb e (a.times g.pos))

/-- The full Grundy sequence for every positive exponent resists
all integer bases. -/
theorem full (hb : 1 < b) (e : A=3^(j+1)) : ¬Automatic b (value A (5*A)) :=
  fun h => bits hb e ⟨Readable.from_machine h (· = 0),Readable.from_machine h (· = 1)⟩

end IMark.Long.SixWaves.Digits
