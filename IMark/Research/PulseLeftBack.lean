import IMark.Research.PulseLeftProof

/-!
# From three scales back to the sampled progression

In game 1,4, if 3n, 6n and 12n have a loss three heaps before
them, then 12n also has a loss thirteen heaps before it. Thus a
whole line of the former kind supplies a whole line of the latter.
The converse uses five samples. A nonempty periodic tail gives both.
-/

namespace IMark.Long.Pulse.Left

open Tracks
open ScaleChange (Rare)

variable {n d m p N : Nat}

theorem compare (hn : 0 < n) (h : ∀ a ∈ [24,72,108,216], Rare 1 (a*n+1)) :
    Rare 1 (12*n) ∨ Rare 1 (216*n) := by
  apply Classical.byContradiction
  intro bad
  refine Check.sound (mode := true) hn ⟨?_,h,by simp⟩ Check.endChecked
  intro a ha
  simp [Check.before] at ha
  rcases ha with rfl|rfl <;> simp <;> grind

theorem from_five (hn : 0 < n) (h : ∀ a ∈ [4,6,9,12,18], Rare 1 (a*n)) :
    L (360*n) := by
  apply Classical.byContradiction
  intro bad
  refine Check.sound (mode := false) hn ⟨?_,by simp [Check.after],fun _ => bad⟩ Check.leftChecked
  intro a ha
  exact ⟨fun _ => rfl,fun _ => h a ha⟩

private theorem nine_twelve (hn : 3 ≤ n) (lo : L (3*n)) (hi : L (6*n)) :
    ¬ Z 1 (6*n-9) ∧ ¬ Z 1 (6*n-12) := by
  have four : ¬ Z 1 (6*n-4) := by
    rw [show 6*n-4 = 6*n-3-1 by omega]
    exact sub_u_ne (by decide) (by omega) hi
  have seven : ¬ Z 1 (6*n-7) := by
    rw [show 6*n-7 = 6*n-3-4 by omega]
    exact sub_v_ne (by decide) (by omega) hi
  constructor
  · intro z
    have a : ¬ Z 1 (6*n-4-4) := by
      rw [show 6*n-4-4 = 6*n-9+1 by omega]
      exact add_u_ne (by decide) z
    have b : ¬ Z 1 (6*n-4-1) := by
      rw [show 6*n-4-1 = 6*n-9+4 by omega]
      exact add_v_ne (by decide) z
    rcases gate_cases (gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ 6*n-4) four a b) with ⟨_,hit⟩|⟨_,_⟩
    · rw [show (6*n-4)/2 = 3*n-3+1 by omega] at hit
      exact add_u_ne (by decide) lo hit
    omega
  intro z
  have a : ¬ Z 1 (6*n-7-4) := by
    rw [show 6*n-7-4 = 6*n-12+1 by omega]
    exact add_u_ne (by decide) z
  have b : ¬ Z 1 (6*n-7-1) := by
    rw [show 6*n-7-1 = 6*n-12+4 by omega]
    exact add_v_ne (by decide) z
  rcases gate_cases (gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
    (by omega : 4 ≤ 6*n-7) seven a b) with ⟨_,_⟩|⟨_,_⟩ <;> omega

private theorem five_eight (hn : 3 ≤ n) (lo : L (3*n)) (hi : L (6*n)) :
    Z 1 (6*n-5) ∧ Z 1 (6*n-8) := by
  obtain ⟨nine,twelve⟩ := nine_twelve hn lo hi
  constructor
  · apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ 6*n-5)).mpr
    refine ⟨?_,?_,?_⟩
    · rwa [show 6*n-5-4 = 6*n-9 by omega]
    · intro z
      apply quotient_ne (Or.inl rfl) (by omega : 0 < 3*n-3) _ lo
      rwa [show 2*(3*n-3) = 6*n-5-1 by omega]
    intro g
    rcases gate_cases g with ⟨_,_⟩|⟨_,_⟩ <;> omega
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4)
    (by omega : 4 ≤ 6*n-8)).mpr
  refine ⟨?_,?_,?_⟩
  · rwa [show 6*n-8-4 = 6*n-12 by omega]
  · rwa [show 6*n-8-1 = 6*n-9 by omega]
  intro g
  rcases gate_cases g with ⟨_,hit⟩|⟨_,_⟩
  · rw [show (6*n-8)/2 = 3*n-3-1 by omega] at hit
    exact sub_u_ne (by decide) (by omega) lo hit
  omega

theorem thirteen (hn : 3 ≤ n) (lo : L (3*n)) (mid : L (6*n)) (hi : L (12*n)) :
    Z 1 (12*n-13) := by
  obtain ⟨five,eight⟩ := five_eight hn lo mid
  have both := nine_twelve (n := 2*n) (by omega)
    (by rw [show 3*(2*n) = 6*n by omega]; exact mid)
    (by rw [show 6*(2*n) = 12*n by omega]; exact hi)
  rw [show 6*(2*n) = 12*n by omega] at both
  have a : ¬ Z 1 (12*n-9-1) := by
    intro z
    apply quotient_ne (Or.inl rfl) (by omega : 0 < 6*n-5) _ five
    rwa [show 2*(6*n-5) = 12*n-9-1 by omega]
  have b : ¬ Z 1 (12*n-12-4) := by
    intro z
    apply quotient_ne (Or.inl rfl) (by omega : 0 < 6*n-8) _ eight
    rwa [show 2*(6*n-8) = 12*n-12-4 by omega]
  apply Classical.byContradiction
  intro bad
  have hit : Z 1 (4*n-3) := by
    rcases gate_cases (gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ 12*n-9) both.1
      (by rwa [show 12*n-9-4 = 12*n-13 by omega]) a) with ⟨_,_⟩|⟨_,e⟩
    · omega
    rwa [show (12*n-9)/3 = 4*n-3 by omega] at e
  rcases gate_cases (gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
    (by omega : 4 ≤ 12*n-12) both.2 b
    (by rwa [show 12*n-12-1 = 12*n-13 by omega])) with ⟨_,e⟩|⟨_,e⟩
  · apply quotient_ne (Or.inl rfl) (by omega : 0 < 3*n-3) _ lo
    rwa [show 2*(3*n-3) = (12*n-12)/2 by omega]
  rw [show (12*n-12)/3 = 4*n-3-1 by omega] at e
  exact sub_u_ne (by decide) (by omega) hit e

def Full (d : Nat) := ∀ m, 0 < m → Rare 1 (d*m)

theorem Full.line (h : Full d) (hd : 0 < d) : Line (360*d) := by
  intro m hm
  rw [Nat.mul_assoc]
  apply from_five (Nat.mul_pos hd hm)
  intro a ha
  have pos : 0 < a := by simp at ha; omega
  rw [show a*(d*m) = d*(a*m) by ac_rfl]
  exact h _ (Nat.mul_pos pos hm)

theorem Line.full (h : Line d) (hd : 0 < d) : Full (2*d) := by
  intro m hm
  have pos := Nat.mul_pos hd hm
  change Z 1 (30*(2*d*m)-13)
  rw [show 30*(2*d*m) = 12*(5*(d*m)) by rw [Nat.mul_assoc 2]; omega]
  apply thirteen (by omega)
  · rw [show 3*(5*(d*m)) = d*(3*(5*m)) by ac_rfl]
    exact h _ (by omega)
  · rw [show 6*(5*(d*m)) = d*(6*(5*m)) by ac_rfl]
    exact h _ (by omega)
  rw [show 12*(5*(d*m)) = d*(12*(5*m)) by ac_rfl]
  exact h _ (by omega)

theorem exists_iff : (∃ d, 0 < d ∧ Full d) ↔
    ∃ b, 0 < b ∧ 3 ∣ b ∧ ¬ 2 ∣ b ∧ Line b := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact (h.line hd).odd_step (by omega)
  rintro ⟨b,hb,_,_,h⟩
  exact ⟨2*b,by omega,h.full hb⟩

theorem Full.pointwise (h : Full d) (hd : 0 < d) : Rank.Pointwise 1 4 :=
  (h.line hd).pointwise (by omega)

theorem pure_full (hp : 0 < p) (pure : Pure 1 p) : Full p := by
  have one : Rare 1 1 := (ScaleChange.first 0).mpr (by decide +kernel)
  have repeatAt : Tail 1 p 1 := ⟨hp,pure⟩
  have all : ∀ a ∈ [24,72,108,216], Rare 1 (a*p+1) := by
    intro a _
    rw [Nat.add_comm]
    exact (repeatAt.repeat (by decide) (Nat.dvd_mul_left p a)).mp one
  have atEnd : Rare 1 p := by
    rcases compare hp all with r|r
    · exact (repeatAt.at_multiples hp (by omega) (Nat.dvd_refl _) (Nat.dvd_mul_left _ _) 0).mpr r
    exact (repeatAt.at_multiples hp (by omega) (Nat.dvd_refl _) (Nat.dvd_mul_left _ _) 0).mpr r
  intro m hm
  have pos := Nat.mul_pos hp hm
  exact (repeatAt.at_multiples hp pos (Nat.dvd_refl _) (Nat.dvd_mul_right _ _) 0).mp atEnd

theorem pure_iff (h : Tail 1 p N) : Pure 1 p ↔ Full p := by
  refine ⟨pure_full h.pos,?_⟩
  intro full
  exact (h.pointwise_iff_pure (v := 4) (by unfold Rank.Star; omega)).mp (full.pointwise h.pos)

theorem Full.normal (h : Full d) (hd : 0 < d) :
    ∃ b, 0 < b ∧ 3 ∣ b ∧ ¬ 2 ∣ b ∧ Full (2*b) := by
  obtain ⟨b,hb,t,o,line⟩ := exists_iff.mp ⟨d,hd,h⟩
  exact ⟨b,hb,t,o,line.full hb⟩

end IMark.Long.Pulse.Left
