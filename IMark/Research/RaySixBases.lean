import IMark.Research.RaySixDigits
import IMark.Research.RaySixPowers
import IMark.Research.SixWavesPower

/-!
# Detecting the powers of six from two outcome bits

In the top row of every odd exponent game with A = 3^(j+1), j even,
inspect heaps A(12n+2) and A(12n+4). For n > 0 their outcome is
(win, loss) exactly when n+1 is a power of six. Consequently the top
row is automatic precisely in power-of-six bases. This applies to all
heaps when A=3.
-/

namespace IMark.Long.SixWaves.Digits

open GrowthBad Complexity RayAutomatic

variable {b A j n : Nat}

private theorem pairTest : ∀ q : Fin 29,
    (loss (tick (tick q.val 1) 0) ≠ true ∧ loss (tick (tick q.val 2) 0) = true ↔
      q.val=5) := by decide +kernel

private theorem enter : ∀ q : Fin 29, ∀ d : Fin 6,
    (tick q.val d.val = 5 ↔ d.val=5 ∧ (q.val=0 ∨ q.val=5)) := by decide +kernel

private theorem small (n : Nat) : state n < 29 := by
  by_cases pos : 0 < n
  · exact Nat.lt_succ_of_le (bounds n pos).2
  rw [show n=0 by omega,start]
  decide

private theorem next_power (pos : 0 < n) :
    SixPower (n+1) ↔ n%6=5 ∧ SixPower (n/6+1) := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => rw [Nat.pow_zero] at h;omega
    | succ k =>
      rw [Nat.pow_succ'] at h
      exact ⟨by omega,k,by omega⟩
  rintro ⟨d,k,h⟩
  exact ⟨k+1,by rw [Nat.pow_succ'];omega⟩

theorem all_fives (n : Nat) : state n=0 ∨ state n=5 ↔ SixPower (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases pos : 0 < n
    · have h : state n ≠ 0 := Nat.ne_of_gt (bounds n pos).1
      rw [or_iff_right h,next_power pos,← ih (n/6) (by omega)]
      have e : state n = tick (state (n/6)) (n%6) := by
        conv => lhs; rw [← Nat.div_add_mod n 6,update _ (by omega)]
      rw [e]
      exact enter ⟨_,small _⟩ ⟨_,by omega⟩
    rw [show n=0 by omega,start]
    exact iff_of_true (.inl rfl) ⟨0,rfl⟩

theorem sample (pos : 0 < n) :
    (value 3 15 (36*n+6) ≠ 0 ∧ value 3 15 (36*n+12) = 0 ↔ SixPower (n+1)) := by
  have h : state n ≠ 0 := Nat.ne_of_gt (bounds n pos).1
  rw [← all_fives,or_iff_right h,ne_eq,← correct,← correct,
    show 36*n+6 = 6*(6*n+1)+0 by omega,show 36*n+12 = 6*(6*n+2)+0 by omega,
    update _ (by decide),update _ (by decide),update _ (by decide),update _ (by decide)]
  exact pairTest ⟨_,small _⟩

theorem scaled_sample (p : Power A j) (pos : 0 < n) :
    (¬Scaled A (12*n+2) ∧ Scaled A (12*n+4) ↔ SixPower (n+1)) := by
  rw [p.zeros,p.zeros]
  unfold Z
  rw [show 3*(12*n+2)=36*n+6 by omega,show 3*(12*n+4)=36*n+12 by omega]
  exact sample pos

theorem necessary (hb : 1 < b) (p : Power A j) (auto : Readable b (Scaled A)) :
    SixPower b := by
  have a := (auto.shift 2).times (by decide : 0 < 12)
  have c := (auto.shift 4).times (by decide : 0 < 12)
  apply base hb
  apply (a.neg.and c).prev.tail 2
  intro n hn
  exact (show SixPower n ↔ SixPower (n-1+1) by rw [Nat.sub_add_cancel (by omega)]).trans
    (scaled_sample p (by omega)).symm

theorem labels_readable {u v : Nat} (a : Automatic b (labels u v)) :
    Readable b (fun n => value u v n=0) :=
  (Readable.from_machine a (· = 0)).congr fun _ => (labels_zero _ _ _).symm

theorem scaled_bases (hb : 1 < b) (p : Power A j) : Readable b (Scaled A) ↔ SixPower b := by
  refine ⟨necessary hb p,?_⟩
  rintro ⟨k,rfl⟩
  have h := group_digits (by decide : 1 < 6) (labels_readable automatic) k
  exact (h.times (by decide : 0 < 3)).congr (fun n => p.zeros n)

theorem bases (hb : 1 < b) : Automatic b (labels 3 15) ↔ SixPower b := by
  constructor
  · intro h
    exact necessary hb (show Power 3 0 from ⟨rfl,by decide⟩)
      ((labels_readable h).times (by decide : 0 < 3))
  rintro ⟨k,rfl⟩
  apply (group_digits (by decide : 1 < 6) (labels_readable automatic) k).machine
  intro m n h
  unfold labels
  simp only [h]

end IMark.Long.SixWaves.Digits
