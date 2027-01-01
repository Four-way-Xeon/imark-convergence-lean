import IMark.Research.ThirtyStepShifts

/-!
# A mixed change test for every positive shift

If the outcome repeats by thirty at the relevant dyadic scales,
a score-one discrepancy can be forced for any positive shift p.
Write p = 2^a q with q odd. Two ordinary centres separated by
5q have scores 1 and 2. Along a doublings, neither chain meets
a multiple of three and both scores flip. The final distance is
5p, so some consecutive pair among the six samples changes at p.

The two comparisons use different shifts. No claim is made that
both indicators change under one and the same arbitrary shift.
-/

namespace IMark.Long.ThirtyShift

open Density Matching ThirtyPattern ThirtyStep GrowthBits IMark.Ternary

variable {u v p q x n y a i r : Nat}

/-- Outcome information over all the dyadic scales to be used. -/
def Stack (u v x p : Nat) :=
  ∀ i, 2^i ≤ 4*p → Segment u v (2^i*x) (2^i*x+(2734+71*p)) 30

private structure Regular (u v z p r : Nat) : Prop where
  word : Word u v z r
  ordinary : 5 ≤ r
  all : Shape u v z (z+(2734+71*p)) r

private theorem regular (g : Row u v) (h : Stack u v x p) (small : 2^i ≤ 2*p) :
    ∃ r, Regular u v (2^i*x) p r := by
  have read (j : Nat) (lo : 2^j ≤ 4*p) :
      ∃ r, Word u v (2^j*x) r ∧ Shape u v (2^j*x) (2^j*x+(2734+71*p)) r := by
    have span : 2^j*x+2734 ≤ 2^j*x+(2734+71*p) := by omega
    obtain ⟨s,ls,w⟩ := classify g (h j lo) span
    exact ⟨s,⟨ls,fun t low up => w t low (Nat.le_trans up span)⟩,w⟩
  obtain ⟨r,w,shape⟩ := read i (by omega)
  obtain ⟨s,hi,_⟩ := read (i+1) (by rw [Nat.pow_succ];omega)
  rw [Nat.pow_succ',Nat.mul_assoc] at hi
  exact ⟨r,w,(w.double hi g).1,shape⟩

private theorem Regular.rule (h : Regular u v x p r) (g : Row u v)
    (lo : x+4≤n) (hi : n≤x+(2734+71*p)) (ph : n%5=centre r) :
    Rule (value u v) symbol n := by
  have nr := h.word.label
  have old := h.ordinary
  unfold centre at ph
  rw [ite_eq_right (by omega : ¬r<5)] at ph
  unfold Row at g
  apply GrowthWeight.local_rule g (by omega)
  · rw [h.all _ (by omega) (by omega),pattern,ite_eq_right (by omega : ¬r<5),decide_eq_true_eq]
    omega
  rw [h.all _ (by omega) (by omega),pattern,ite_eq_right (by omega : ¬r<5),decide_eq_true_eq]
  omega

private theorem initial (x q r : Nat) :
    ∃ y, x+4 ≤ y ∧ y ≤ x+33 ∧ y%5=centre r ∧ ¬2 ∣ y ∧ ¬3 ∣ y ∧ ¬3 ∣ 2*y+5*q := by
  have off : centre r < 5 := by unfold centre;split <;>omega
  let c := if (5*q)%3=1 then 5 else 1
  let t := x+4+(c+6-(x+4)%6)%6
  let y := t+6*((centre r+5-t%5)%5)
  have tr : t%6=c := by unfold t c;split <;>omega
  have by₀ : y%6=c := by unfold y;omega
  have by₁ : y%5=centre r := by unfold y;omega
  refine ⟨y,by unfold y t;omega,by unfold y t;omega,by₁,?_⟩
  unfold c at by₀
  split at by₀ <;> omega

private theorem flip {b : Bool} (step : Rule (value u v) symbol (2*n))
    (off : ¬3 ∣ n) (base : value u v n=symbol b) : value u v (2*n)=symbol (!b) := by
  apply step
  · intro miss;omega
  · intro _
    rwa [show 2*n/2=n by omega,Bool.not_not]
  intro m;omega

private theorem advance (g : Row u v) (h : Stack u v x p) (odd : ¬2 ∣ q)
    (small : 2^a*q ≤ p) :
    ∃ y r b, Word u v (2^(a+1)*x) r ∧ y%5=centre r ∧
      2^(a+1)*x+4 ≤ y ∧ y ≤ 2^(a+1)*x+33*2^(a+1) ∧
      ¬3 ∣ y ∧ ¬3 ∣ y+5*(2^a*q) ∧
      value u v y=symbol b ∧ value u v (y+5*(2^a*q))=symbol (!b) := by
  induction a with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at small
    simp only [Nat.zero_add,Nat.pow_one,Nat.pow_zero,Nat.one_mul]
    obtain ⟨r,low⟩ := regular (i := 0) g h (by simp;omega)
    obtain ⟨s,high⟩ := regular (i := 1) g h (by simp;omega)
    rw [Nat.pow_zero,Nat.one_mul] at low
    rw [Nat.pow_one] at high
    have phase := (low.word.double high.word g).2
    obtain ⟨m,lo,up,rem,bare,off,next⟩ := initial x q r
    have base : value u v m=symbol false :=
      low.rule g lo (by omega) rem false (by simp)
        (fun dv => False.elim (bare dv)) (fun dv => False.elim (off dv))
    have both : value u v (2*m)=symbol true :=
      flip (high.rule g (by omega) (by omega) (by omega)) off base
    refine ⟨2*m,s,true,high.word,by omega,by omega,by omega,by omega,next,both,?_⟩
    exact high.rule g (by omega) (by omega) (by omega) false (by simp)
      (by intro dv;omega) (fun dv => False.elim (next dv))
  | succ a ih =>
    have old := small
    rw [Nat.pow_succ',Nat.mul_assoc] at old
    obtain ⟨y,r,b,w,rem,lo,hi,off,miss,here,there⟩ := ih (by omega)
    have enough : 2^(a+1) ≤ p :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<q)) small
    obtain ⟨s,next⟩ := regular (i := a+1+1) g h (by rw [Nat.pow_succ];omega)
    have ep : 2^(a+1+1) = 2*2^(a+1) := Nat.pow_succ'
    rw [ep,Nat.mul_assoc] at next ⊢
    have phase := (w.double next.word g).2
    rw [show 2^(a+1)*q = 2*(2^a*q) by rw [Nat.pow_succ',Nat.mul_assoc]]
    have eq : 2*y+5*(2*(2^a*q))=2*(y+5*(2^a*q)) := by omega
    refine ⟨2*y,s,!b,next.word,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
    · exact flip (next.rule g (by omega) (by omega) (by omega)) off here
    rw [eq]
    exact flip (next.rule g (by omega) (by omega) (by omega)) miss there

theorem odd_part (pos : 0<p) : ∃ a q, p=2^a*q ∧ ¬2 ∣ q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases even : 2 ∣ p
    · obtain ⟨a,q,eq,off⟩ := ih (p/2) (by omega) (by omega)
      exact ⟨a+1,q,by rw [Nat.pow_succ',Nat.mul_assoc,← eq,Nat.mul_div_cancel' even],off⟩
    exact ⟨0,p,by simp,even⟩

/-- The scale d is twice the exact power of two in p. -/
theorem score_one (g : Row u v) (decomp : p=2^a*q)
    (odd : ¬2 ∣ q) (h : Stack u v x p) :
    ∃ t, t ≤ 33*2^(a+1)+4*p ∧ Diff u v p 1 (2^(a+1)*x+t) := by
  obtain ⟨y,_,b,_,_,lo,up,_,_,left,right⟩ := advance g h odd
    (show 2^a*q ≤ p by omega)
  rw [← decomp] at right
  apply Classical.byContradiction
  intro no
  have reach (i : Nat) (le : i ≤ 5) : value u v y=1 ↔ value u v (y+i*p)=1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      apply (ih (by omega)).trans
      have small := Nat.mul_le_mul_right p (show i≤4 by omega)
      have shift : y+i*p=2^(a+1)*x+(y+i*p-2^(a+1)*x) := by omega
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨y+i*p-2^(a+1)*x,by omega,?_⟩
      rwa [← shift]
  have same := reach 5 (by decide)
  rw [left,right] at same
  cases b <;> simp [symbol] at same

/-- At every base the failure of the mixed test has an explicit
witness at one of the dyadic multiples. -/
theorem any_shift (g : Row u v) (pos : 0<p) (x : Nat) :
    (∃ i t, 2^i ≤ 4*p ∧ t ≤ 2704+71*p ∧ Diff u v 30 0 (2^i*x+t)) ∨
    (∃ i t, 2^i ≤ 2*p ∧ t ≤ 70*p ∧ Diff u v p 1 (2^i*x+t)) := by
  by_cases h : Stack u v x p
  · obtain ⟨a,q,d,odd⟩ := odd_part pos
    obtain ⟨t,le,diff⟩ := score_one g d odd h
    have bound := Nat.le_mul_of_pos_right (2^a) (by omega : 0<q)
    rw [← d] at bound
    have small : 2^(a+1) ≤ 2*p := by rw [Nat.pow_succ];omega
    exact .inr ⟨a+1,t,small,by omega,diff⟩
  obtain ⟨i,bad⟩ := Classical.not_forall.mp h
  obtain ⟨lo,miss⟩ := Classical.not_imp.mp bad
  obtain ⟨y,fail⟩ := Classical.not_forall.mp miss
  obtain ⟨hy,fail⟩ := Classical.not_imp.mp fail
  obtain ⟨hi,absent⟩ := Classical.not_imp.mp fail
  exact .inl ⟨i,y-2^i*x,lo,by omega,by rwa [Nat.add_sub_of_le hy]⟩

theorem mixed_positive (g : Row u v) (pos : 0<p) :
    LowerDensity (fun n => Diff u v 30 0 n ∨ Diff u v p 1 n) := by
  apply Classical.byContradiction
  intro rare
  obtain ⟨x,_,clean⟩ := avoid rare (4*p) (2704+71*p) 0
  rcases any_shift g pos x with ⟨i,t,bound,le,hit⟩|⟨i,t,bound,le,hit⟩
  · exact clean (2^i) (Nat.pow_pos (by decide)) bound _ (by omega) (by omega) (.inl hit)
  exact clean (2^i) (Nat.pow_pos (by decide)) (by omega) _ (by omega) (by omega) (.inr hit)

/-- A zero lower density of outcome changes at thirty would by
itself force unbounded weights. -/
theorem unbounded_of_rare (g : Row u v) (rare : ¬LowerDensity (Diff u v 30 0)) :
    OffsetGrid.Unbounded u v := by
  apply (sheets_iff g).mp
  intro k
  obtain ⟨x,hx,clean⟩ := avoid rare (6^k) 2734 1
  refine ⟨x,hx,fun i j hi hj n lo up => ?_⟩
  have size := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hi)
    (Nat.pow_le_pow_right (by decide : 0<3) hj)
  rw [← Nat.mul_pow] at size
  unfold GrowthSquare.place at lo up
  exact Classical.byContradiction fun miss =>
    clean _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      size n (by omega) (by omega) miss

theorem no_bound_of_rare (g : Row u v) (rare : ¬LowerDensity (Diff u v 30 0)) :
    ¬∃ c, PaperBound u v c :=
  ((sheets_iff g).mpr (unbounded_of_rare g rare)).no_bound g

/-- On the unbounded-weight branch every positive shift has
arbitrarily late stretches with an actual score-one change in
each consecutive chunk of 72p comparisons. -/
theorem one_chunks (g : Row u v) (h : OffsetGrid.Unbounded u v) (pos : 0<p)
    (L A : Nat) : ∃ B, A < B ∧ ∀ j, j < L →
      ∃ t, t < 72*p ∧ Diff u v p 1 (B+72*p*j+t) := by
  obtain ⟨a,q,eq,odd⟩ := odd_part pos
  let step := 36*q
  let width := 4*p*(step*L)+(2734+71*p)
  obtain ⟨x,large,rows⟩ := GrowthSquare.ordinary_square g h (4*p) width A
  have identity : 2^(a+1)*step=72*p := by
    unfold step
    rw [Nat.pow_succ,eq,show (72:Nat)=2*36 by decide]
    ac_rfl
  have bound : 2^(a+1) ≤ 2*p := by
    have := Nat.le_mul_of_pos_right (2^a) (by omega : 0<q)
    rw [Nat.pow_succ]
    omega
  refine ⟨2^(a+1)*x,Nat.lt_of_lt_of_le large
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))),fun j lt => ?_⟩
  have stack : Stack u v (x+step*j) p := by
    intro i le n lo hi
    have small : i < 4*p+1 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self (by decide))) le)
    have law := rows i 0 small (by omega)
    simp only [GrowthSquare.place,Nat.pow_zero,Nat.mul_one] at law
    rw [Nat.mul_add] at lo hi
    have room := Nat.mul_le_mul le (Nat.mul_le_mul_left step (Nat.le_of_lt lt))
    have first := law (n-2^i*x) (by unfold width;omega)
    have next := law (n+30-2^i*x) (by unfold width;omega)
    rw [show 2^i*x+(n-2^i*x)=n by omega] at first
    rw [show 2^i*x+(n+30-2^i*x)=n+30 by omega,
      show (n+30-2^i*x)%5=(n-2^i*x)%5 by omega] at next
    exact first.trans next.symm
  obtain ⟨t,le,hit⟩ := score_one g eq odd stack
  rw [Nat.mul_add,← Nat.mul_assoc (2^(a+1)) step j,identity] at hit
  exact ⟨t,by omega,hit⟩

def oneChange (u v p n : Nat) :=
  if value u v n=1 ↔ value u v (n+p)=1 then 0 else 1

private theorem count_chunks {B L : Nat}
    (hit : ∀ j, j<L → ∃ t, t<72*p ∧ Diff u v p 1 (B+72*p*j+t)) :
    L ≤ total (oneChange u v p) B (72*p*L) := by
  induction L with
  | zero => omega
  | succ L ih =>
    have prev := ih (fun j lt => hit _ (by omega))
    obtain ⟨t,small,diff⟩ := hit L (by omega)
    rw [Nat.mul_succ,total_add]
    have now : oneChange u v p (B+72*p*L+t) = 1 := by
      rw [oneChange,ite_eq_right diff]
    have part := total_add (oneChange u v p) (B+72*p*L) t (72*p-t-1+1)
    rw [show t+(72*p-t-1+1)=72*p by omega,
      show 72*p-t-1+1=72*p-t by omega] at part
    have tail := total_add (oneChange u v p) (B+72*p*L+t) 1 (72*p-t-1)
    rw [show 1+(72*p-t-1)=72*p-t by omega,show total (oneChange u v p) (B+72*p*L+t) 1=1 by simp [total,now]] at tail
    omega

theorem one_intervals (g : Row u v) (h : OffsetGrid.Unbounded u v) (pos : 0<p)
    (L A : Nat) : ∃ B, A < B ∧ L ≤ total (oneChange u v p) B (72*p*L) := by
  obtain ⟨B,late,hit⟩ := one_chunks g h pos L A
  exact ⟨B,late,count_chunks hit⟩

private theorem union_count {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] (N : Nat) :
    tally (fun n => P n ∨ Q n) N ≤ tally P N + tally Q N := by
  let left := (List.range N).filter fun i => decide (P i)
  let right := (List.range N).filter fun i => decide (Q i)
  have sizes : tally P N + tally Q N = (left ++ right).length := List.length_append.symm
  rw [sizes]
  unfold tally
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro i step
  rw [List.mem_filter,decide_eq_true_eq] at step
  rcases step with ⟨lo,z|y⟩
  · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨lo,decide_eq_true z⟩))
  exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨lo,decide_eq_true y⟩))

/-- If either type of change has zero lower density, then the
other one has positive upper density on prefixes. -/
private theorem transfer {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (many : LowerDensity (fun n => P n ∨ Q n)) (few : ¬LowerDensity P) :
    ∃ C, 0<C ∧ ∀ B, ∃ N, B≤N ∧ N ≤ C*tally Q N := by
  obtain ⟨C,S,pos,lower⟩ := many
  refine ⟨2*C,by omega,fun B => ?_⟩
  have miss : ¬ ∀ N, S+B ≤ N → N ≤ (2*C)*tally P N :=
    fun h => few ⟨_,_,by exact Nat.mul_pos (by decide : 0<2) pos,h⟩
  obtain ⟨N,bad⟩ := Classical.not_forall.mp miss
  obtain ⟨large,small⟩ := Classical.not_imp.mp bad
  have sum := Nat.le_trans (lower N (by omega))
    (Nat.mul_le_mul_left C (union_count (P := P) (Q := Q) N))
  rw [Nat.mul_add] at sum
  rw [Nat.mul_assoc] at small
  exact ⟨N,by omega,by rw [Nat.mul_assoc];omega⟩

theorem one_prefixes (g : Row u v) (pos : 0<p) (rare : ¬LowerDensity (Diff u v 30 0)) :
    ∃ C, 0<C ∧ ∀ B, ∃ N, B≤N ∧ N ≤ C*tally (Diff u v p 1) N :=
  transfer (mixed_positive g pos) rare

end IMark.Long.ThirtyShift
