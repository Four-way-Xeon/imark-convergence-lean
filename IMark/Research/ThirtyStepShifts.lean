import IMark.Research.ThirtyStepDensity

/-!
# Positive density of changes for shifts outside 12ℕ and 18ℕ

For either starred game and a fixed shift p divisible by neither
12 nor 18, compare the two indicators for scores zero and one.
On six prescribed scales they cannot all agree with their shifted
copies. This applies also when five divides p.

First the outcome periods collapse to thirty. On the ordinary
templates, the two subtraction options at a centre are zero. Hence
its actual score is 1 if no division is legal and alternates between
1 and 2 along successive doublings or triplings without interference.
-/

namespace IMark.Long.ThirtyShift

open Density Matching ThirtyPattern ThirtyStep
open IMark.Ternary

variable {u v x y p q a b n m t : Nat}

/-- A change in either of the two indicators. -/
def ChangeAt (u v p n : Nat) :=
  ¬((value u v n = 0 ↔ value u v (n+p) = 0) ∧
    (value u v n = 1 ↔ value u v (n+p) = 1))

instance (u v p n : Nat) : Decidable (ChangeAt u v p n) := by unfold ChangeAt;infer_instance

def Scale (d : Nat) := d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=6 ∨ d=8

def span (p : Nat) := 217*p+2734

structure Strip (u v x p q : Nat) : Prop where
  localWord : Word u v x q
  all : Shape u v x (x+span p) q
  five : 5 ∣ p

private theorem extract (g : Row u v) (large : 33110 ≤ x)
    (two : ¬12 ∣ p) (three : ¬18 ∣ p) (h : Segment u v x (x+span p) p) :
    ∃ q, Strip u v x p q := by
  have rep : Segment u v x (x+span p) 30 := by
    by_cases six : 6 ∣ p
    · exact Quad.thirty g h (by omega) (by unfold span;omega)
    have step := PeriodCopy.five g h six (by unfold span;omega)
    intro m lo hi
    exact PeriodCopy.shift (n := 6) step lo hi
  have room : x+2734 ≤ x+span p := by unfold span;omega
  obtain ⟨q,small,shape⟩ := classify g rep room
  exact ⟨q,⟨small,fun y lo up => shape y lo (Nat.le_trans up room)⟩,shape,
    (shape.divisors g small h (by unfold span;omega)).1⟩

private theorem Strip.centre_rule (s : Strip u v x p q) (g : Row u v) (ord : 5≤q)
    (lo : x+4 ≤ n) (hi : n ≤ x+span p) (phase : n%5=centre q) :
    GrowthBits.Rule (value u v) GrowthBits.symbol n := by
  have labels := s.localWord.label
  unfold centre at phase
  rw [ite_eq_right (by omega : ¬q<5)] at phase
  unfold Row at g
  apply GrowthWeight.local_rule g (by omega)
  · rw [s.all _ (by omega) (by omega),pattern,ite_eq_right (by omega : ¬q<5),decide_eq_true_eq]
    omega
  rw [s.all _ (by omega) (by omega),pattern,ite_eq_right (by omega : ¬q<5),decide_eq_true_eq]
  omega

private theorem one (rule : GrowthBits.Rule (value u v) GrowthBits.symbol n)
    (off : ¬2 ∣ n) (miss : ¬3 ∣ n) : value u v n=1 :=
  rule false (by simp) (fun dv => False.elim (off dv)) (fun dv => False.elim (miss dv))

private theorem two (rule : GrowthBits.Rule (value u v) GrowthBits.symbol n)
    (even : 2 ∣ n) (miss : ¬3 ∣ n) (low : value u v (n/2) = 1) : value u v n=2 :=
  rule true (fun no => False.elim (no even)) (fun _ => low) (fun dv => False.elim (miss dv))

private theorem base (x p q : Nat) :
    ∃ y, x+4 ≤ y ∧ y ≤ x+33 ∧ y%5=centre q ∧ ¬2 ∣ y ∧ ¬3 ∣ y ∧ ¬3 ∣ 2*y+p := by
  have off : centre q < 5 := by unfold centre;split <;>omega
  let r := if p%3=1 then 5 else 1
  let b := x+4+(r+6-(x+4)%6)%6
  let y := b+6*((centre q+5-b%5)%5)
  have br : b%6=r := by unfold b r;split <;>omega
  have by₀ : y%6=r := by unfold y;omega
  have by₁ : y%5=centre q := by unfold y;omega
  refine ⟨y,by unfold y b;omega,by unfold y b;omega,by₁,?_⟩
  unfold r at by₀
  split at by₀ <;> omega

private theorem phase_at (s : Strip u v x p q) (g : Row u v) (ord : 5≤q)
    (lo : x+4 ≤ n) (hi : n ≤ x+span p) (phase : n%5=centre q)
    (odd : ¬2 ∣ n) (off : ¬3 ∣ n) : value u v n=1 :=
  one (s.centre_rule g ord lo hi phase) odd off

/-- The contradiction uses score one at only a single position
and its shift. The other sampled comparisons may all use outcomes. -/
theorem forced_one (g : Row u v) (large : 33110 ≤ x) (no12 : ¬12 ∣ p) (no18 : ¬18 ∣ p)
    (reps : ∀ d, Scale d → Segment u v (d*x) (d*x+span p) p) :
    ∃ d, (d=2 ∨ d=3 ∨ d=4) ∧ ∃ t, t ≤ 132 ∧
      ¬(value u v (d*x+t)=1 ↔ value u v (d*x+t+p)=1) := by
  have reads (d) (ok : Scale d) := extract g
    (Nat.le_trans large (Nat.le_mul_of_pos_left x (show 0<d by unfold Scale at ok;omega)))
    no12 no18 (reps d ok)
  obtain ⟨i,s₁⟩ := reads 1 (by unfold Scale;omega)
  rw [Nat.one_mul] at s₁
  obtain ⟨j,s₂⟩ := reads 2 (by unfold Scale;omega)
  obtain ⟨k,s₃⟩ := reads 3 (by unfold Scale;omega)
  obtain ⟨l,s₄⟩ := reads 4 (by unfold Scale;omega)
  obtain ⟨r,s₆⟩ := reads 6 (by unfold Scale;omega)
  obtain ⟨w,s₈⟩ := reads 8 (by unfold Scale;omega)
  have hi := s₁.localWord.double s₂.localWord g
  have hj := s₂.localWord.double
    (by rw [show 2*(2*x)=4*x by omega];exact s₄.localWord : Word u v (2*(2*x)) l) g
  have hk := s₃.localWord.double
    (by rw [show 2*(3*x)=6*x by omega];exact s₆.localWord : Word u v (2*(3*x)) r) g
  have hl := s₄.localWord.double
    (by rw [show 2*(4*x)=8*x by omega];exact s₈.localWord : Word u v (2*(4*x)) w) g
  have kphase := ((s₁.localWord.triple s₃.localWord g).1 hk.1).2
  have five := s₁.five
  obtain ⟨y,lo,up,rem,odd,off,avoid⟩ := base x p i
  have first := phase_at s₁ g hi.1 lo (by unfold span;omega) rem odd off
  have second : value u v (2*y)=2 := by
    apply two (s₂.centre_rule g hj.1 (by omega) (by unfold span;omega) (by omega))
      (by omega) (by omega)
    rwa [show 2*y/2=y by omega]
  by_cases ev : 2 ∣ p
  · by_cases tr : 3 ∣ p
    · have fourth : value u v (4*y)=1 := by
        apply s₄.centre_rule g hl.1 (by omega : 4*x+4 ≤ 4*y)
          (by unfold span;omega) (by omega) false
        · simp
        · intro _
          rwa [show 4*y/2=2*y by omega]
        intro dv
        omega
      have next : value u v (4*y+p)=2 := by
        apply two (s₄.centre_rule g hl.1 (by omega) (by unfold span;omega) (by omega))
          (by omega) (by omega)
        apply phase_at s₂ g hj.1 (by omega) (by unfold span;omega) (by omega) (by omega) (by omega)
      refine ⟨4,by omega,4*y-4*x,by omega,?_⟩
      rw [show 4*x+(4*y-4*x)=4*y by omega,fourth,next]
      decide
    have third : value u v (3*y)=2 := by
      apply s₃.centre_rule g hk.1 (by omega : 3*x+4 ≤ 3*y)
        (by unfold span;omega) (by omega) true
      · intro _ miss;omega
      · intro dv;omega
      intro _
      rwa [show 3*y/3=y by omega]
    have next : value u v (3*y+p)=1 :=
      phase_at s₃ g hk.1 (by omega) (by unfold span;omega) (by omega) (by omega) (by omega)
    refine ⟨3,by omega,3*y-3*x,by omega,?_⟩
    rw [show 3*x+(3*y-3*x)=3*y by omega,third,next]
    decide
  have next : value u v (2*y+p)=1 :=
    phase_at s₂ g hj.1 (by omega) (by unfold span;omega) (by omega) (by omega) avoid
  refine ⟨2,by omega,2*y-2*x,by omega,?_⟩
  rw [show 2*x+(2*y-2*x)=2*y by omega,second,next]
  decide

/-- Compare a specified score bit. -/
def Diff (u v p l n : Nat) := ¬(value u v n=l ↔ value u v (n+p)=l)

instance (u v p l n : Nat) : Decidable (Diff u v p l n) := by unfold Diff;infer_instance

def wide (p : Nat) := 216*p+2734

theorem alternative (g : Row u v) (large : 33110 ≤ x) (a : ¬12 ∣ p) (b : ¬18 ∣ p) :
    (∃ d, Scale d ∧ ∃ t, t ≤ wide p ∧ Diff u v p 0 (d*x+t)) ∨
    (∃ d, (d=2 ∨ d=3 ∨ d=4) ∧ ∃ t, t ≤ 132 ∧ Diff u v p 1 (d*x+t)) := by
  by_cases h : ∀ d, Scale d → Segment u v (d*x) (d*x+span p) p
  · exact .inr (forced_one g large a b h)
  obtain ⟨d,miss⟩ := Classical.not_forall.mp h
  obtain ⟨small,off⟩ := Classical.not_imp.mp miss
  unfold Segment at off
  obtain ⟨m,fail⟩ := Classical.not_forall.mp off
  obtain ⟨lo,fail⟩ := Classical.not_imp.mp fail
  obtain ⟨hi,bad⟩ := Classical.not_imp.mp fail
  exact .inl ⟨d,small,m-d*x,by unfold wide span at *;omega,by rwa [Nat.add_sub_of_le lo]⟩

private def back (D : List Nat) (W y : Nat) :=
  D.flatMap fun d => (List.range (W/d+1)).map fun i => y/d-i

private def locations (P : Nat → Prop) [DecidablePred P] (N : Nat) :=
  (List.range N).filter fun n => decide (P n)

private def cover (D : List Nat) (W : Nat) (P : Nat → Prop) [DecidablePred P] (N : Nat) :=
  (locations P N).flatMap (back D W)

private theorem covered {P : Nat → Prop} [DecidablePred P] {D : List Nat} {d W N : Nat}
    (ok : d ∈ D) (pos : 0 < d) (le : t ≤ W) (small : d*x+t < N) (hit : P (d*x+t)) :
    x ∈ cover D W P N := by
  apply List.mem_flatMap.mpr
  refine ⟨d*x+t,?_,List.mem_flatMap.mpr ⟨d,ok,?_⟩⟩
  · simp [locations,small,hit]
  apply List.mem_map.mpr
  refine ⟨t/d,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right le)),?_⟩
  rw [Nat.add_comm (d*x),Nat.add_mul_div_left _ _ pos]
  omega

private theorem back_size (p y : Nat) :
    (back [1,2,3,4,6,8] (wide p) y).length=513*p+6497 ∧
    (back [2,3,4] 132 y).length=146 := by
  simp only [back,wide,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_map,
    List.length_range,List.length_nil,and_true,Nat.div_one]
  omega

private theorem cover_size {P : Nat → Prop} [DecidablePred P] (D : List Nat) (W N C : Nat)
    (len : ∀ y, (back D W y).length=C) : (cover D W P N).length=C*tally P N := by
  unfold cover
  rw [List.length_flatMap]
  simp only [len,List.map_const',List.sum_replicate_nat]
  exact Nat.mul_comm _ _

/-- Every compared first position is below N. The shift p is
independent of N. A change of the score-one bit has a bounded
backward cost independent of p. -/
theorem frequency (g : Row u v) (a : ¬12 ∣ p) (b : ¬18 ∣ p) (N : Nat) :
    N ≤ 216*p+267614+(4104*p+51976)*tally (Diff u v p 0) N +
      1168*tally (Diff u v p 1) N := by
  let L := (N-wide p+7)/8
  let A := cover [1,2,3,4,6,8] (wide p) (Diff u v p 0) N
  let B := cover [2,3,4] 132 (Diff u v p 1) N
  have subset : List.range L ⊆ List.range 33110 ++ A ++ B := by
    intro x hx
    have low := List.mem_range.mp hx
    by_cases short : x < 33110
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_range.mpr short))))
    have bound : 8*x+wide p < N := by unfold L at low;omega
    rcases alternative g (by omega : 33110 ≤ x) a b with
      ⟨d,ok,t,le,hit⟩|⟨d,ok,t,le,hit⟩
    · have mul := Nat.mul_le_mul_right x (show d ≤ 8 by unfold Scale at ok;omega)
      have mem : d ∈ ([1,2,3,4,6,8] : List Nat) := by simpa [Scale] using ok
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
        (covered mem (by unfold Scale at ok;omega) le (by omega) hit))))
    have mul := Nat.mul_le_mul_right x (show d ≤ 8 by omega)
    have mem : d ∈ ([2,3,4] : List Nat) := by simp;omega
    exact List.mem_append.mpr (.inr (covered mem (by omega) le (by unfold wide at bound;omega) hit))
  have count := List.nodup_range.length_le_of_subset subset
  have sizeA : A.length=(513*p+6497)*tally (Diff u v p 0) N :=
    cover_size _ _ _ _ (fun y => (back_size p y).1)
  have sizeB : B.length=146*tally (Diff u v p 1) N :=
    cover_size _ _ _ _ (fun y => (back_size p y).2)
  rw [List.length_range,List.length_append,List.length_append,List.length_range,sizeA,sizeB] at count
  unfold L wide at count
  rw [show 4104*p+51976=8*(513*p+6497) by omega,Nat.mul_assoc 8]
  omega

private theorem tally_le {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (impl : ∀ n, P n → Q n) (N : Nat) : tally P N ≤ tally Q N := by
  unfold tally
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro n h
  rw [List.mem_filter,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,impl _ h.2⟩

theorem pair_frequency (g : Row u v) (a : ¬12 ∣ p) (b : ¬18 ∣ p) (N : Nat) :
    N ≤ 216*p+267614+(4104*p+53144)*tally (ChangeAt u v p) N := by
  have zero : tally (Diff u v p 0) N ≤ tally (ChangeAt u v p) N :=
    tally_le (fun _ diff eq => diff eq.1) N
  have one : tally (Diff u v p 1) N ≤ tally (ChangeAt u v p) N :=
    tally_le (fun _ diff eq => diff eq.2) N
  have large := Nat.mul_le_mul_left (4104*p+51976) zero
  have count := frequency g a b N
  rw [show 4104*p+53144=4104*p+51976+1168 by omega,Nat.add_mul]
  omega

theorem score_frequency (g : Row u v) (a : ¬12 ∣ p) (b : ¬18 ∣ p) (N : Nat) :
    N ≤ 216*p+267614+(4104*p+53144)*tally (fun n => value u v n ≠ value u v (n+p)) N := by
  apply Nat.le_trans (pair_frequency g a b N)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply tally_le
  intro n hit eq
  apply hit
  rw [eq]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem positive (g : Row u v) (a : ¬12 ∣ p) (b : ¬18 ∣ p) :
    LowerDensity (ChangeAt u v p) := by
  refine ⟨2*(4104*p+53144),2*(216*p+267614),by omega,fun N large => ?_⟩
  have := pair_frequency g a b N
  rw [Nat.mul_assoc]
  omega

theorem score_positive (g : Row u v) (a : ¬12 ∣ p) (b : ¬18 ∣ p) :
    LowerDensity (fun n => value u v n ≠ value u v (n+p)) := by
  refine ⟨2*(4104*p+53144),2*(216*p+267614),by omega,fun N large => ?_⟩
  have := score_frequency g a b N
  rw [Nat.mul_assoc]
  omega

end IMark.Long.ThirtyShift
