import IMark.Research.CommonThinShell

/-!
# Recovering both event sequences from common wins

When both games are on the pointwise-failure branch the common winning
bit at 10i-4 and 20i+3 recovers the first and second events respectively.
Every exceptional loss is also an ordinary loss of the other game.
-/

namespace IMark.Long.CommonRay

open SevenGrid.Left Rank.Phase14 Waves23

variable {a b i n : Nat}

structure Rules (a b : Nat) : Prop where
  first : Tail.Law a
  second : Rays.Law b

def cut (a b : Nat) := 4*a+16*b+30

theorem rules_iff :
    (¬ Rank.Pointwise 1 4 ∧ ¬ Rank.Pointwise 2 3) ↔ ∃ a b, Rules a b := by
  rw [Tail.failure_iff,Rank.Phase23.failure_iff_rays]
  constructor
  · rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
    exact ⟨a,b,p,q⟩
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a,h.first⟩,⟨b,h.second⟩⟩

theorem double_left (h : Rays.Law b) (l : 2*b ≤ n) :
    L (5*n) ↔ (2 ∣ n ∧ Rays.event (n/2)) ∨ (¬ 2 ∣ n ∧ RayCounts.paired (n/2)) := by
  by_cases e : 2 ∣ n
  · simp only [e,true_and,not_true_eq_false,false_and,or_false,Rays.event]
    rw [show 10*(n/2)=5*n by omega]
  simp only [e,false_and,not_false_eq_true,true_and,false_or]
  rw [show 5*n=10*(n/2)+5 by omega]
  exact h.odd _ (by omega)

theorem double_right (h : Rays.Law b) (l : b ≤ 4*i) :
    R (5*(4*i)) ↔ Rays.event i := by
  rw [h.right _ l,and_iff_right (by omega : 2 ∣ 4*i),show 5*(4*i/2)=10*i by omega]
  rfl

theorem Rules.read14 (h : Rules a b) (l : cut a b ≤ i) :
    Tail.event i ↔ Win (10*i-4) := by
  unfold cut at l
  have q := h.first.right_rule (2*i-1) (by omega)
  unfold Tail.doubled at q
  rw [and_iff_right (by omega : 2 ∣ 2*i-1+1),show (2*i-1+1)/2=i by omega] at q
  have off : ¬ R (5*(2*i-1)) := by
    intro z
    have := ((h.second.right _ (by omega)).mp z).1
    omega
  rw [show 10*i-4=5*(2*i-1)+1 by omega]
  change Tail.event i ↔ ¬ Tail.right (2*i-1) ∧ ¬ R (5*(2*i-1))
  rw [q]
  exact ⟨fun e => ⟨fun n => n e,off⟩,fun p => Classical.byContradiction p.1⟩

private theorem three_off (h : Rays.Law b) (l : 3*b ≤ i) :
    ¬ B (5*(4*i)+3) ↔ Rays.event i := by
  have q := h.three (4*i) (by omega)
  have inherited : 3 ∣ 4*i → R (5*(4*i/3)) → Rays.event i := by
    intro d z
    apply (h.even i (by omega)).mpr
    refine ⟨by omega,?_⟩
    apply (double_right h (i := i/3) (by omega)).mp
    rwa [show 4*(i/3)=4*i/3 by omega]
  rw [double_right h (i := i) (by omega)] at q
  constructor
  · intro n
    apply Classical.byContradiction
    intro e
    exact n (q.mpr ⟨e,fun d => False.elim (d (by omega)),fun d z => e (inherited d z)⟩)
  · exact fun e z => (q.mp z).1 e

theorem Rules.read23 (h : Rules a b) (l : cut a b ≤ i) :
    Rays.event i ↔ Win (20*i+3) := by
  unfold cut at l
  have q := three_off h.second (i := i) (by omega)
  rw [show 20*i+3=5*(4*i)+3 by omega]
  constructor
  · intro e
    refine ⟨?_,q.mpr e⟩
    intro z
    have d := ((h.second.even i (by omega)).mp e).1
    have k : Tail.event (4*i+1) := by
      unfold Tail.event
      rw [show 5*(4*i+1)-2=5*(4*i)+3 by omega]
      exact z
    have := ((h.first.triple _ (by omega)).mp k).1
    omega
  · exact fun w => q.mp w.2

theorem Rules.left (h : Rules a b) (l : cut a b ≤ n) (z : B (5*n-1)) : A (5*n-1) := by
  unfold cut at l
  have d : 3 ∣ n/2 := by
    rcases (double_left h.second (n := n) (by omega)).mp z with ⟨_,q⟩|⟨_,q,_⟩
    · exact ((h.second.even _ (by omega)).mp q).1
    · exact ((h.second.even _ (by omega)).mp q).1
  apply (h.first.left_rule n (by omega)).mpr
  constructor <;> intro e
  · have u := h.first.odd _ (by omega) e
    have v := ((h.first.triple _ (by omega)).mp e).1
    omega
  · have u := ((h.first.triple _ (by omega)).mp e).1
    omega

theorem Rules.right (h : Rules a b) (l : cut a b ≤ n) (z : B (5*n+1)) : A (5*n+1) := by
  unfold cut at l
  have d := ((h.second.right n (by omega)).mp z).1
  apply (h.first.right_rule n (by omega)).mpr
  rintro ⟨u,_⟩
  omega

theorem Rules.three (h : Rules a b) (l : cut a b ≤ n) (z : A (5*n+3)) : B (5*n+3) := by
  unfold cut at l
  have e : Tail.event (n+1) := by
    unfold Tail.event
    rw [show 5*(n+1)-2=5*n+3 by omega]
    exact z
  have odd := h.first.odd _ (by omega) e
  obtain ⟨u,q⟩ := (h.first.triple _ (by omega)).mp e
  have v := ((h.first.triple _ (by omega)).mp q).1
  apply (h.second.three n (by omega)).mpr
  refine ⟨?_,fun d => False.elim (d (by omega)),fun d => by omega⟩
  intro r
  obtain ⟨_,left⟩ := (h.second.right n (by omega)).mp r
  have div : 9 ∣ n/2/2 := by
    have t : Rays.event (n/2/2) := by
      rcases (double_left h.second (by omega)).mp left with ⟨_,w⟩|⟨_,w,_⟩ <;> exact w
    obtain ⟨a,b⟩ := (h.second.even _ (by omega)).mp t
    have := ((h.second.even _ (by omega)).mp b).1
    omega
  omega

end IMark.Long.CommonRay
