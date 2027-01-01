import IMark.Research.PulseFirst

/-!
# A full sample progression independent of the power of two

Suppose the first game's samples have period 2^a*b from sample
one. Removing the factors of two from the auxiliary L progression
gives a new complete progression of marked samples with step 2*b
times an odd integer. Stepping through its multiples and using the
period removes that final odd multiplier.
-/

namespace IMark.Long.Pulse.Left

variable {a b d t : Nat}

private theorem odd_multiple (o : ¬ 2 ∣ t) (a : Nat) :
    ∃ s k, t*s = 1+2^a*k := by
  induction a with
  | zero => exact ⟨1,t-1,by simp; omega⟩
  | succ a ih =>
    obtain ⟨s,k,eq⟩ := ih
    by_cases e : 2 ∣ k
    · obtain ⟨l,rfl⟩ := e
      exact ⟨s,l,by rw [Nat.pow_succ,Nat.mul_assoc]; exact eq⟩
    obtain ⟨l,hl⟩ := (show 2 ∣ k+t by omega)
    refine ⟨s+2^a,l,?_⟩
    rw [Nat.mul_add,eq,Nat.mul_comm t (2^a),Nat.add_assoc,← Nat.mul_add,
      hl,Nat.pow_succ,Nat.mul_assoc]

private theorem odd_scale (a : Nat) : ¬ 2 ∣ 3^a*45 := by
  induction a with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega

/-- The extra multiplier is explicit and odd. No period is needed. -/
theorem Full.strip (h : Full (2^a*b)) (hb : 0 < b) :
    Full (2*(3^(a+3)*45*b)) := by
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := a)) hb
  have left := h.line pos
  rw [show 360*(2^a*b) = 2^(a+3)*(45*b) by
    rw [Nat.pow_add,show 360 = 2^3*45 by decide]
    ac_rfl] at left
  have lower := left.strip (by omega) (by omega)
  rw [← Nat.mul_assoc] at lower
  exact lower.full (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) hb)

theorem remove_odd (h : Pure 1 (2^a*b)) (hb : 0 < b) (o : ¬ 2 ∣ t)
    (line : Full (2*(t*b))) : Full (2*b) := by
  obtain ⟨s,k,eq⟩ := odd_multiple o a
  have hs : 0 < s := by
    by_cases z : s = 0
    · rw [z,Nat.mul_zero] at eq
      omega
    omega
  have pos : 0 < 2^a*b := Nat.mul_pos (Nat.pow_pos (by decide)) hb
  have tail : Tail 1 (2^a*b) 1 := ⟨pos,h⟩
  intro m hm
  have matchAt : 2*(t*b)*(s*m) = 2*b*m+(2^a*b)*(2*(k*m)) := by
    rw [show 2*(t*b)*(s*m) = 2*b*m*(t*s) by ac_rfl,eq,Nat.mul_add,Nat.mul_one]
    congr 1
    ac_rfl
  have seen := line (s*m) (Nat.mul_pos hs hm)
  rw [matchAt] at seen
  have big : 0 < 2*b*m := Nat.mul_pos (by omega) hm
  exact (tail.repeat big (Nat.dvd_mul_right _ _)).mpr seen

theorem odd_part (h : Pure 1 (2^a*b)) (hb : 0 < b) : Full (2*b) := by
  have pos : 0 < 2^a*b := Nat.mul_pos (Nat.pow_pos (by decide)) hb
  exact remove_odd h hb (odd_scale (a+3)) ((pure_full pos h).strip hb)

/-- A single failed sample excludes every power-of-two multiple of b
as a period on a nonempty tail. -/
theorem no_dyadic_period {m N n : Nat} (hb : 0 < b) (hm : 0 < m)
    (miss : ¬ ScaleChange.Rare 1 (2*b*m)) (hn : N ≤ n) (hit : ScaleChange.Rare 1 n) :
    ∀ a, ¬ Tail 1 (2^a*b) N := by
  intro a tail
  have pure := (Modular.tail_divisor (.inl ⟨rfl,rfl⟩) tail hn hit).1
  exact miss (odd_part pure hb _ hm)

end IMark.Long.Pulse.Left
