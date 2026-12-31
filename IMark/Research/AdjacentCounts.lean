import IMark.Research.WrongDensity
import IMark.Research.Floor14
import IMark.Research.Floor23

/-!
# Adjacent prediction counts and the sharp lower density

The test reads only the numbers of zero predictions at adjacent starts.
It does not compare individual outcomes. An incorrect zero tail has
frequency 3/10 and disagrees with truth on 7/10 of all heaps. Hence
the true zero frequency is at least 4/10 in the limit. The coarse
finite thresholds below leave room for both error terms.
-/

namespace IMark.Long.AdjacentCounts

open Rank Stars Wrong Density Floor

variable {u v a b n A : Nat} {f p : Nat → Nat}

/-- Zeros predicted on the same absolute interval [A,A+n) by the
all-zero initial history placed at a. -/
def tally (u v a A n : Nat) := zeros (guess u v a 0) A n

/-- A one-sided increase by more than five percent of the interval. -/
def Rise (u v a : Nat) : Prop :=
  ∃ L, ∀ A n, L ≤ n → 20*tally u v a A n+n < 20*tally u v (a+1) A n

private theorem triangle (f : Nat → Nat) (u v A n : Nat) :
    total (observed u v f true) A n ≤ zeros f A n + count u v A n ∧
    count u v A n ≤ zeros f A n + total (observed u v f true) A n ∧
    zeros f A n ≤ count u v A n + total (observed u v f true) A n := by
  unfold zeros count
  induction n generalizing A with
  | zero => simp [total]
  | succ n ih =>
    have := ih (A+1)
    rw [total,total,total]
    simp only [observed,ite_true,flag,mark]
    by_cases h : f A = 0 <;> by_cases k : value u v A = 0 <;> simp [h,k] <;> omega

private theorem bounds (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f) :
    ∃ L, ∀ A n, L ≤ n → 100*zeros f A n ≤ 31*n ∧ 38*n ≤ 100*count u v A n := by
  obtain ⟨K,hK⟩ := (errors g hf he).frequency 10 (by decide)
  obtain ⟨B,hB⟩ := (guesses g hf he).frequency 10 (by decide)
  refine ⟨K+B,fun A n hn => ?_⟩
  have := (hK A n (by omega)).2
  have hh := (hB A n (by omega)).1
  change 10*(10*zeros f A n) ≤ _ at hh
  have := (triangle f u v A n).1
  omega

private theorem rise (g : Star u v) (ha : ¬ Settles u v (guess u v a 0))
    (hb : Settles u v (guess u v (a+1) 0)) : Rise u v a := by
  obtain ⟨K,hK⟩ := bounds g (guess_zero_legal g a).1 ha
  obtain ⟨B,hB⟩ := (settled_errors hb).frequency 20 (by decide)
  refine ⟨K+B+1,fun A n hn => ?_⟩
  have := hK A n (by omega)
  have := (hB A n (by omega)).1
  have := (triangle (guess u v (a+1) 0) u v A n).2.1
  unfold tally
  omega

private theorem represented (g : Star u v) (hf : Follows u v a f) :
    ∃ b, a ≤ b ∧ b ≤ a+Rank.span u ∧
      (Settles u v f ↔ Settles u v (guess u v b 0)) := by
  have hs := Nat.sub_lt (Nat.two_pow_pos v) (by decide : 0 < 1)
  obtain ⟨b,ha,hb,h⟩ := OneSeed.captures g hs _ a _ (zero_tracks hf)
  have he := same_of_frame g (fromBits_tracks g (block u v 0) b (2^v-1))
    (zero_tracks (guess_zero_legal g b).1) (Nat.le_refl b) (Nat.le_refl _)
    (by rw [fromBits_frame g hs,zero_guess_frame g])
  have eq (n : Nat) (hn : a+Rank.span u ≤ n) : f n = 0 ↔ guess u v b 0 n = 0 := by
    simpa only [bit,decide_eq_true_eq] using
      Bool.eq_iff_iff.mp ((h n hn).trans (he n (by omega)))
  refine ⟨b,ha,hb,?_⟩
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t+a+Rank.span u,fun n hn => (eq n (by omega)).symm.trans (ht n (by omega))⟩
  rintro ⟨t,ht⟩
  exact ⟨t+a+Rank.span u,fun n hn => (eq n (by omega)).trans (ht n (by omega))⟩

private theorem failure (g : Star u v) (hp : ¬ Pointwise u v) :
    ∃ a, ¬ Settles u v (guess u v a 0) := by
  exact Classical.not_forall.mp (show ¬ ∀ a, Settles u v (guess u v a 0)
    from fun h => hp ((pointwise_iff_correct g).mpr h))

/-- If pointwise convergence fails, every sufficiently late group of
20 starts for {1,4}, or 12 for {2,3}, contains an adjacent rise. -/
theorem frequent (g : Star u v) (hp : ¬ Pointwise u v) :
    ∃ T, ∀ A, T ≤ A → ∃ b, A ≤ b ∧ b < A+2*Rank.span u ∧ Rise u v b := by
  obtain ⟨T,hT⟩ := failure g hp
  refine ⟨T,fun A hA => ?_⟩
  have hf : Follows u v A (guess u v T 0) :=
    fun n hn => (guess_zero_legal g T).1 n (by omega)
  obtain ⟨b,hb,hl,he⟩ := represented g hf
  obtain ⟨d,hd,hu,ht⟩ := represented g (real_follows g.pos.1 g.pos.2 b)
  have hs : Settles u v (guess u v d 0) := ht.mp ⟨0,fun _ _ => Iff.rfl⟩
  apply Classical.byContradiction
  intro no
  have bad (i : Nat) (hi : b ≤ i) (hk : i ≤ d) : ¬ Settles u v (guess u v i 0) := by
    induction i with
    | zero =>
      have e : b = 0 := by omega
      simpa only [e] using mt he.mpr hT
    | succ i ih =>
      by_cases e : b=i+1
      · rw [← e];exact mt he.mpr hT
      exact fun h => no ⟨i,by omega,by omega,rise g (ih (by omega) (by omega)) h⟩
  exact bad d hd (Nat.le_refl _) hs

private theorem no_rise (g : Star u v) (hp : Pointwise u v) (a : Nat) :
    ¬ Rise u v a := by
  rintro ⟨L,hL⟩
  obtain ⟨s,hs⟩ := hp a
  obtain ⟨t,ht⟩ := hp (a+1)
  have eq (A n : Nat) (ha : s+t ≤ A) : tally u v a A n = tally u v (a+1) A n := by
    unfold tally zeros
    induction n generalizing A with
    | zero => rfl
    | succ n ih =>
      rw [total,total,ih (A+1) (by omega),flag,flag,hs _ (guess_zero_legal g _).1 A (by omega),
        ht _ (guess_zero_legal g _).1 A (by omega)]
  have h := hL (s+t) L (Nat.le_refl _)
  rw [eq _ _ (Nat.le_refl _)] at h
  omega

/-- Only the predicted zero counts are compared. The intervals for the
two starts are identical, and can depend on the pair of starts. -/
theorem pointwise_iff (g : Star u v) :
    Pointwise u v ↔ ∀ a L, ∃ A n, L ≤ n ∧
      20*tally u v (a+1) A n ≤ 20*tally u v a A n+n := by
  constructor
  · intro hp a L
    apply Classical.byContradiction
    intro bad
    exact no_rise g hp a ⟨L,fun A n hn => Nat.lt_of_not_ge fun h => bad ⟨A,n,hn,h⟩⟩
  intro h
  apply Classical.byContradiction
  intro hp
  obtain ⟨T,hT⟩ := frequent g hp
  obtain ⟨a,_,_,L,hL⟩ := hT T (Nat.le_refl _)
  obtain ⟨A,n,hn,he⟩ := h a L
  exact Nat.not_lt_of_ge he (hL A n hn)

/-- In fact the origin may always be the first heap at which both
predictions use updates. Only the length varies. -/
theorem pointwise_iff_prefix (g : Star u v) :
    Pointwise u v ↔ ∀ a L, ∃ n, L ≤ n ∧
      20*tally u v (a+1) (a+1+v) n ≤ 20*tally u v a (a+1+v) n+n := by
  constructor
  · intro hp a L
    have settles (i : Nat) : Settles u v (guess u v i 0) := (pointwise_iff_correct g).mp hp i
    obtain ⟨s,hs⟩ := (settled_errors (settles a)).frequency 4 (by decide)
    obtain ⟨t,ht⟩ := (settled_errors (settles (a+1))).frequency 4 (by decide)
    let n := L+s+t
    refine ⟨n,by unfold n;omega,?_⟩
    have := (hs (a+1+v) n (by unfold n;omega)).1
    have := (ht (a+1+v) n (by unfold n;omega)).1
    have := (triangle (guess u v a 0) u v (a+1+v) n).2.1
    have := (triangle (guess u v (a+1) 0) u v (a+1+v) n).2.2
    unfold tally
    omega
  intro h
  apply (pointwise_iff g).mpr
  intro a L
  obtain ⟨n,hn,hc⟩ := h a L
  exact ⟨a+1+v,n,hn,hc⟩

theorem failure_iff (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ T, ∀ A, T ≤ A →
      ∃ b, A ≤ b ∧ b < A+2*Rank.span u ∧ Rise u v b := by
  refine ⟨frequent g,?_⟩
  rintro ⟨T,hT⟩ hp
  obtain ⟨a,_,_,ha⟩ := hT T (Nat.le_refl _)
  exact no_rise g hp a ha

/-- Pointwise failure requires at least 38% true zeros on every
sufficiently long interval, already incompatible with sharpness. -/
theorem pointwise_of_sharp (g : Star u v) (hs : Floor.Sharp u v) : Pointwise u v := by
  apply Classical.byContradiction
  intro hp
  obtain ⟨a,ha⟩ := failure g hp
  obtain ⟨L,hL⟩ := bounds g (guess_zero_legal g a).1 ha
  obtain ⟨A,n,hn,he⟩ := hs 2 (L+1) (by decide)
  have := (hL A n (by omega)).2
  omega

/-- Attaining the lower endpoint would settle both convergence
questions for that game, with opposite answers. -/
theorem sharp_consequences (g : Star u v) (hs : Floor.Sharp u v) :
    Pointwise u v ∧ ¬ ∃ c, PaperBound u v c := by
  refine ⟨pointwise_of_sharp g hs,?_⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Floor14.no_uniform hs
  exact Floor23.no_uniform hs

end IMark.Long.AdjacentCounts
