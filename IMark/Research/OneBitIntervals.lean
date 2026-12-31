import IMark.Research.OneBit

/-!
# A density gap and a pointwise version of the one-bit tests

In the absence of a uniform bound, one common interval of starts
catches all delays up to any prescribed length. Even within each
aligned subinterval of 60 starts, at least one test of each type at
each such delay fails. If pointwise convergence fails, all sufficiently
late aligned intervals have this property simultaneously for all delays.
-/

namespace IMark.Long.OneBit

open Rank SplitCount Density

variable {u v a b n m d T A N : Nat} {z : Kind}

/-- Some prediction, with the true division inputs, still makes an
outcome error at m. No legality assumption on its initial values. -/
def Split (u v a m : Nat) :=
  ∃ f, Follows u v a f ∧ ¬ (f m = 0 ↔ value u v m = 0)

def Miss (u v b d : Nat) (z : Kind) := ∃ j, j < 60 ∧ ¬ Pass z u v (b+j) d

theorem miss_iff : Miss u v b d z ↔ ¬ Success u v b d z := by
  unfold Miss Success
  simp

theorem Split.miss (h : Split u v a m) (g : Star u v)
    (hb : 108 ≤ b) (div : 36 ∣ b) (ha : a+v ≤ b)
    (hd : 36 ≤ d) (late : b+d-d%36+96 ≤ m) (z : Kind) :
    Miss u v b d z := by
  obtain ⟨f,hf,bad⟩ := h
  exact miss_iff.mpr fun ok => bad (local_test g hf hb div ha hd ok m late)

def failBit (z : Kind) (u v d a : Nat) :=
  if predicted u v a (a+d) = other z u v a (a+d) then 0 else 1

def failures (u v b N d : Nat) (z : Kind) :=
  total (failBit z u v d) b N

theorem Miss.count (h : Miss u v b d z) : 1 ≤ failures u v b 72 d z := by
  obtain ⟨j,hj,f⟩ := h
  have ht := total_add (failBit z u v d) b j (71-j+1)
  unfold Pass at f
  have part : total (failBit z u v d) (b+j) (71-j+1) =
      failBit z u v d (b+j) + total (failBit z u v d) (b+j+1) (71-j) := rfl
  rw [show j+(71-j+1) = 72 by omega,part,failBit,ite_eq_right f] at ht
  unfold failures
  omega

theorem count_of_blocks (h : ∀ k, k < N → Miss u v (b+72*k) d z) :
    N ≤ failures u v b (72*N) d z := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have done := ih (fun k hk => h k (by omega))
    unfold failures
    rw [Nat.mul_succ,total_add]
    exact Nat.add_le_add done (h n (by omega)).count

/-- Disjoint 60-start windows at stride 72. -/
theorem Split.count (h : Split u v a m) (g : Star u v)
    (hb : 108 ≤ b) (div : 36 ∣ b) (ha : a+v ≤ b) (hd : 36 ≤ d)
    (late : b+72*N+d-d%36+24 ≤ m) (z : Kind) :
    N ≤ failures u v b (72*N) d z := by
  apply count_of_blocks
  intro k hk
  exact h.miss g (by omega) (Nat.dvd_add div (Nat.dvd_trans (by decide : 36 ∣ 72) (Nat.dvd_mul_right _ k)))
    (by omega) hd (by omega) z

theorem unbounded_blocks (g : Star u v) (bad : ¬ ∃ c, PaperBound u v c) (A N T : Nat) :
    ∃ b, A ≤ b ∧ 108 ≤ b ∧ 36 ∣ b ∧
      ∀ k, k ≤ N → ∀ d, 36 ≤ d → d ≤ T → ∀ z, Miss u v (b+36*k) d z := by
  let horizon := A+36*N+T+240
  have fail : ¬ ZeroGuess u v horizon := fun h => bad ⟨_,restore g h⟩
  obtain ⟨a,f⟩ := Classical.not_forall.mp fail
  obtain ⟨m,h⟩ := Classical.not_forall.mp f
  obtain ⟨hm,ne⟩ := Classical.not_imp.mp h
  have sep : Split u v a m := ⟨_,(guess_zero_legal g a).1,ne⟩
  let b := 36*((a+A+108)/36+1)
  have align : 36 ∣ b := Nat.dvd_mul_right _ _
  have hv : v ≤ 4 := by unfold Star at g;omega
  refine ⟨b,by unfold b;omega,by unfold b;omega,align,?_⟩
  intro k hk d hd cap z
  unfold horizon at hm
  exact sep.miss g (by unfold b;omega) (Nat.dvd_add align (Nat.dvd_mul_right _ _))
    (by unfold b;omega) hd (by unfold b;omega) z

/-- Without a common bound, the error rate is at least 1/72 on
arbitrarily long common intervals of starts. This is a horizontal count
over starts, not a proportion of errors made by one fixed prediction. -/
theorem unbounded_iff_density (g : Star u v) :
    (¬ ∃ c, PaperBound u v c) ↔ ∀ A N T, ∃ b, A ≤ b ∧ 36 ∣ b ∧
      ∀ d, 36 ≤ d → d ≤ T → ∀ z, N ≤ failures u v b (72*N) d z := by
  constructor
  · intro no A N T
    obtain ⟨b,ha,_,hd,h⟩ := unbounded_blocks g no A (2*N) T
    refine ⟨b,ha,hd,?_⟩
    intro d hd le z
    apply count_of_blocks
    intro k hk
    simpa only [show 36*(2*k) = 72*k by omega] using h (2*k) (by omega) d hd le z
  rintro h ⟨c,hc⟩
  obtain ⟨b,hb,_,big⟩ := h v 1 (c+36)
  have zero (m l : Nat) (hm : v ≤ m) : failures u v m l (c+36) .truth = 0 := by
    unfold failures
    induction l generalizing m with
    | zero => rfl
    | succ l ih =>
      have eq := pass_of_bound g hc hm (by omega : c+1 ≤ c+36) .truth
      unfold Pass at eq
      rw [total,failBit,ite_eq_left eq,ih _ (by omega)]
  have := big (c+36) (by omega) (by omega) .truth
  rw [zero b _ hb] at this
  omega

private theorem common (g : Star u v) (pw : Pointwise u v) (b n : Nat) :
    ∃ T, ∀ j, j < n → ∀ d, T ≤ d → Pass .truth u v (b+j) d := by
  induction n with
  | zero => exact ⟨0,by intros;omega⟩
  | succ n ih =>
    obtain ⟨T,early⟩ := ih
    obtain ⟨M,late⟩ := (pointwise_iff_correct g).mp pw (b+n)
    refine ⟨max T M,?_⟩
    intro j hj d hd
    by_cases eq : j = n
    · subst j
      rw [Pass,predict_zero g (by omega),other,Bool.eq_iff_iff]
      simpa only [trueBit,bit,decide_eq_true_eq] using late (b+n+d) (by omega)
    exact early _ (by omega) d (by omega)

theorem pointwise_iff_success (g : Star u v) :
    Pointwise u v ↔ ∀ A, ∃ b, A ≤ b ∧ 36 ∣ b ∧ ∃ d z, 36 ≤ d ∧ Success u v b d z := by
  constructor
  · intro pw A
    obtain ⟨T,h⟩ := common g pw (36*A) 60
    exact ⟨36*A,by omega,Nat.dvd_mul_right _ _,T+36,.truth,by omega,
      fun j hj => h j hj _ (by omega)⟩
  intro yes
  apply (pointwise_iff_correct g).mpr
  intro a
  obtain ⟨b,hb,align,d,z,hd,h⟩ := yes (a+v+108)
  exact ⟨_,local_test g (guess_zero_legal g a).1 (by omega) align (by omega) hd h⟩

theorem failure_iff_miss (g : Star u v) :
    (¬ Pointwise u v) ↔ ∃ A, ∀ b, A ≤ b → 36 ∣ b →
      ∀ d, 36 ≤ d → ∀ z, Miss u v b d z := by
  rw [pointwise_iff_success g]
  constructor
  · intro h
    obtain ⟨A,no⟩ := Classical.not_forall.mp h
    exact ⟨A,fun b hb al d hd z => miss_iff.mpr fun ok => no ⟨b,hb,al,d,z,hd,ok⟩⟩
  rintro ⟨A,no⟩ h
  obtain ⟨b,hb,al,d,z,hd,ok⟩ := h A
  exact miss_iff.mp (no b hb al d hd z) ok

end IMark.Long.OneBit
