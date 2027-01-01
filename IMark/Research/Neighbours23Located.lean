import IMark.Research.Neighbours23Finite
import IMark.Research.Neighbours23Exclusion

/-!
# Locating a left hit from a certified interval of disagreement

The original interval gives an explicit index to test, and the finite
alternative supplies both an upper and a lower bound on the returned
index. In particular the density bound no longer needs a previously
known losing heap on the progression.
-/

namespace IMark.Long.Neighbours23.Reverse

variable {D δ a c n : Nat}

/-- Every three-gate window fully inside the disagreement must fail. -/
theorem no_gate_in_window (bad : ¬ Sparse.LocalBound 2 3 a c)
    (lo : a+31 ≤ 72*(D*n)) (hi : 72*(D*n) ≤ a+c+28) :
    gateBit (12*(D*n)-10) ≠ true := by
  intro hit
  let m := 12*(D*n)-10
  have three : Rank.Reset 2 3 (Rank.block 2 3 0) (6*m+29) 3 := by
    rw [Rank.Observation.triple]
    simpa only [gateBit,m,Bool.and_eq_true,Nat.add_assoc,Nat.reduceAdd,and_assoc] using hit
  apply bad
  intro f g hf hg b hb
  have agree := (Rank.reset_iff (.inr ⟨rfl,rfl⟩ : Rank.Star 2 3)).mp three
  have e := agree.extend (by unfold m; omega : a ≤ 6*m+29)
    (by unfold m; omega : 6*m+29+3 ≤ a+c) _ _
    (Rank.zero_tracks hf.1) (Rank.zero_tracks hg.1) b hb
  simpa [Rank.bit] using e

/-- The same finite list works simultaneously on every known interval. -/
theorem window_list (hd : ¬ 5 ∣ D) :
    ∃ δ, δ ≤ 48363720 ∧ ¬ 5 ∣ δ ∧ ∀ a c, ¬ Sparse.LocalBound 2 3 a c →
      ∀ n, 2 ≤ D*n → a+31 ≤ 72*(D*n) → 72*(D*n) ≤ a+c+28 → Seen D δ n := by
  obtain ⟨δ,small,unit,rule⟩ := finite_alternative hd
  refine ⟨δ,small,unit,?_⟩
  intro a c bad n big lo hi
  exact (rule _ big).resolve_left (no_gate_in_window bad lo hi)

/-- Find the first potential reset whose three seeds start no earlier
than the given heap. -/
def site (D : Nat) := (Sparse.tripleStart+30)/(72*D)+1

def stop (D : Nat) := rangeLimit D * site D

private theorem position (hd : 0 < D) :
    Sparse.tripleStart+30 < 72*(D*site D) ∧
    72*(D*site D) ≤ Sparse.tripleStart+30+72*D := by
  have e := Nat.div_add_mod (Sparse.tripleStart+30) (72*D)
  have b := Nat.mod_lt (Sparse.tripleStart+30) (by omega : 0 < 72*D)
  unfold site
  rw [← Nat.mul_assoc,Nat.mul_succ]
  omega

private theorem fits {a b d : Nat} (large : 1000 ≤ a) (small : d ≤ 54529)
    (lo : a+30 < 72*b) (hi : 72*b ≤ a+30+72*d) :
    2 ≤ b ∧ a+31 ≤ 72*b ∧ 72*b ≤ a+3926100+28 := by omega

theorem small_list (hd : ¬ 5 ∣ D) (small : D ≤ 54529) :
    ∃ δ, δ ≤ 48363720 ∧ ¬ 5 ∣ δ ∧ Seen D δ (site D) := by
  obtain ⟨δ,lim,unit,search⟩ := window_list hd
  have bad : ¬ Sparse.LocalBound 2 3 Sparse.tripleStart 3926100 := by
    rw [(Sparse.triple_adjacent23 _).2]
    decide
  have start : 1000 ≤ Sparse.tripleStart := by rw [Sparse.triple_start_eq]; decide +kernel
  obtain ⟨lo,hi⟩ := position (by omega : 0 < D)
  obtain ⟨a,b,c⟩ := fits start small lo hi
  exact ⟨δ,lim,unit,search Sparse.tripleStart 3926100 bad (site D) a b c⟩

theorem witness (hd : ¬ 5 ∣ D) (small : D ≤ 54529) :
    ∃ r, site D-48363720 ≤ r ∧ r ≤ stop D ∧ 1 < D*r ∧ Z (D*r-1) := by
  obtain ⟨δ,lim,_,i,j,room,hit⟩ := small_list hd small
  have lower : 48363722 ≤ site D := by
    obtain ⟨lo,_⟩ := position (by omega : 0 < D)
    have huge : 200000000000000 ≤ Sparse.tripleStart := by
      rw [Sparse.triple_start_eq]
      decide +kernel
    have := Nat.mul_le_mul_right (site D) small
    omega
  have base := Nat.le_mul_of_pos_left (site D) (Nat.mul_pos
    (Nat.pow_pos (n := i) (by decide : 0 < 2)) (Nat.pow_pos (n := j) (by decide : 0 < 3)))
  have top : 2^i*3^j*site D ≤ stop D := Nat.mul_le_mul_right _ room
  rcases hit with z|⟨_,z⟩
  · exact ⟨_,by omega,top,Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by omega)),z⟩
  exact ⟨2^i*3^j*site D-δ,by omega,by omega,
    Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by omega)),z⟩

/-- All constants are explicit functions of D. -/
theorem located_density (hd : ¬ 5 ∣ D) (small : D ≤ 54529) (N : Nat) :
    (N-stop D) / (15552 * (CoprimeSteps.radius D)^2 * (D*stop D-1)^2) ≤
      ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨r,_,up,pos,z⟩ := witness hd small
  apply Nat.le_trans _ (left_coprime_density hd pos z N)
  apply Nat.le_trans (Nat.div_le_div_right (Nat.sub_le_sub_left up N))
  apply Nat.div_le_div_left
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left D up) _) _)
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos
    (by unfold CoprimeSteps.radius; omega))) (Nat.pow_pos (by omega))

end IMark.Long.Neighbours23.Reverse
