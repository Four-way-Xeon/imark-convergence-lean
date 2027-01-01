import IMark.Research.PulseMergeExact
import IMark.Research.Pointwise
import IMark.Research.Transfer14Delay

/-!
# From local monochromatic triggers to full numerical convergence

The implications allow different qualifying run types at different
locations. No recurrence or gap assumption is made on the actual data.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

open Rank

variable {u v a b e c d n m len : Nat} {p : Nat → Bool} {loss : Bool}

private def scores (u v a : Nat) (p : Nat → Bool) (m : Nat) : Nat :=
  if 0<u ∧ u<v ∧ a+v≤m then
    mex (scores u v a p (m-v) :: scores u v a p (m-u) :: divValues u v m)
  else if p m then 0 else 1
termination_by m
decreasing_by all_goals omega

private theorem realises (g : Star u v) (hp : Rank.Tracks u v a (block u v 0) p) :
    Follows u v a (scores u v a p) ∧ ∀ i, (p i=true ↔ scores u v a p i=0) := by
  have pos := g.pos
  have hf : Follows u v a (scores u v a p) := by
    intro i hi
    rw [scores,ite_eq_left ⟨pos.1,pos.2,hi⟩]
  refine ⟨hf,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases ready : a+v≤i
    · rw [hp _ ready, Tracks.zero_iff hf ready]
      simp only [block,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
        Nat.not_lt_zero,false_or]
      have h₁ := ih (i-u) (by omega)
      have h₂ := ih (i-v) (by omega)
      grind
    rw [scores,ite_eq_right (by omega)]
    cases p i <;> simp

/-- At least one run fits the interval in the sense that its first
sample can be updated and its certified deadline is at or before b.
The sampled observations themselves may extend beyond b. -/
def Fits (u a b : Nat) : Prop :=
  ∃ n len loss c, Run u n len loss ∧ Deadline u len loss c ∧ 5-u ≤ c ∧
     a+(5-u)≤start n ∧ start n+c≤b+(5-u)

theorem fits (h : Run u n len loss) (r : Deadline u len loss c)
    (long : 5-u≤c) (left : a+(5-u)≤start n) (right : start n+c≤b+(5-u)) :
    Fits u a b := ⟨n,len,loss,c,h,r,long,left,right⟩

theorem Fits.le (h : Fits u a b) : a≤b := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  omega

theorem Fits.agree (h : Fits u a b) (g : Star u (5-u)) :
    Agree u (5-u) (block u (5-u) 0) a b := by
  obtain ⟨n,len,loss,c,run,rule,_,ready,last⟩ := h
  intro p q hp hq i hi
  obtain ⟨fp,rp⟩ := realises g hp
  obtain ⟨fq,rq⟩ := realises g hq
  apply Bool.eq_iff_iff.mpr
  rw [rp,rq,rule n run _ _ fp ready i (by omega),rule n run _ _ fq ready i (by omega)]

theorem pair (g : Star u (5-u)) (first : Fits u a b) (second : Fits u c d)
    (sep : b+555≤c) {f : Nat → Nat} (hf : Follows u (5-u) a f) (late : d+675≤m) :
    f m=value u (5-u) m :=
  two_resets g (first.agree g) first.le (second.agree g) sep second.le hf late

theorem recurring (g : Star u (5-u)) (hits : ∀ a, ∃ b, Fits u a b) :
    Pointwise u (5-u) := by
  intro a
  obtain ⟨b,l⟩ := hits a
  obtain ⟨d,r⟩ := hits (b+555)
  exact ⟨d+675,fun _ hp _ hi => pair g l r (Nat.le_refl _) hp hi⟩

theorem bounded14 (hits : ∀ a, Fits 1 a (a+c)) : PaperBound 1 4 (c+493) := by
  apply bound_of_zero14_tight
  exact fun a => (hits a).agree (.inl ⟨rfl,rfl⟩)

theorem bounded23 (hits : ∀ a, Fits 2 a (a+c)) : PaperBound 2 3 (2*c+685) := by
  apply bound_of_zero23
  exact fun a => (hits a).agree (.inr ⟨rfl,rfl⟩)

/-- A sufficient list. Longer runs include the displayed prefixes. -/
def Signal (u n : Nat) :=
  if u=1 then Run 1 n 6 false else Run 2 n 5 true ∨ Run 2 n 5 false

private theorem signal_fits (g : Star u (5-u)) (s : Signal u n)
    (left : a+(5-u)≤start n)
    (right : start n+(if u=1 then 91 else 21)≤b+(5-u)) : Fits u a b := by
  rcases g with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact fits s Win14Six.bound (by decide) left right
  rw [Signal,ite_eq_right (by decide)] at s
  rcases s with h|h
  · exact fits h Loss23Five.bound (by decide) left right
  exact fits h Win23Five.bound (by decide) left (by change start n+21≤_ at right;omega)

theorem signal_pointwise (g : Star u (5-u)) (hits : ∀ x, ∃ n, x≤n ∧ Signal u n) :
    Pointwise u (5-u) := by
  apply recurring g
  intro a
  obtain ⟨n,lo,h⟩ := hits (a+5)
  exact ⟨start n+91,signal_fits g h (by unfold start;omega) (by split <;> omega)⟩

theorem signal14 (hits : ∀ x, ∃ n, x≤n ∧ n≤x+c ∧ Signal 1 n) :
    PaperBound 1 4 (6*c+589) := by
  rw [show 6*c+589=6*c+96+493 by omega]
  apply bounded14
  intro a
  obtain ⟨n,lo,hi,h⟩ := hits ((a+4)/6)
  exact signal_fits (.inl ⟨rfl,rfl⟩) h (by unfold start;omega)
    (by rw [ite_eq_left rfl];unfold start;omega)

theorem signal23 (hits : ∀ x, ∃ n, x≤n ∧ n≤x+c ∧ Signal 2 n) :
    PaperBound 2 3 (12*c+737) := by
  rw [show 12*c+737=2*(6*c+26)+685 by omega]
  apply bounded23
  intro a
  obtain ⟨n,lo,hi,h⟩ := hits ((a+3)/6)
  exact signal_fits (.inr ⟨rfl,rfl⟩) h (by unfold start;omega)
    (by rw [ite_eq_right (by decide : ¬2=1)];unfold start;omega)

end IMark.Long.Pulse.Sixth.Merge
