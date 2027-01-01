import IMark.Research.GapExpansion
import IMark.Research.ComplexityGapStars
import IMark.Research.Transfer14ObservationAutomatic

/-!
# Empty aligned reset blocks for the two starred games

The two-base criterion is unconditional. To reduce it to one base it
suffices that the observation rectangles exist at arbitrary depths.
The one-base conclusion applies separately in every base, with no
restriction to powers of two and three.
-/

namespace IMark.Long.Rank

open IMark.Gaps

variable {u v k l m n A C b : Nat}

theorem pointwise_iff_late_bit (g : Star u v) :
    Pointwise u v ↔ Late (resetBit u v 0) := by
  simp only [pointwise_iff_late g,LateResets,Late,resetBit,resets_iff g]

theorem bound_iff_scale_rules (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ Pointwise u v ∧
      ScaleRule (resetBit u v 0) 2 ∧ ScaleRule (resetBit u v 0) 3 := by
  rw [bound_iff_reset g,bounded_iff_rules,pointwise_iff_late_bit g]

theorem bound_of_scale_rules (g : Star u v) (h : Pointwise u v)
    (two : Expands (resetBit u v 0) 2 k l A)
    (three : Expands (resetBit u v 0) 3 m n C) (kl : k < l) (mn : m < n) :
    PaperBound u v (2*(width u+2^k*3^m*(max A C+2))+transferDelay u) :=
  bound_of_reset g (two.bounded_of_late three kl mn ((pointwise_iff_late_bit g).mp h))

theorem pointwise_unbounded_iff_splits (g : Star u v) :
    (Pointwise u v ∧ ¬ ∃ c, PaperBound u v c) ↔
      Splits (resetBit u v 0) 2 ∨ Splits (resetBit u v 0) 3 := by
  rw [pointwise_iff_late_bit g,bound_iff_reset g,late_unbounded_iff_splits]

/-- The same base witnesses all pairs of suffix lengths. -/
theorem splits_of_pointwise (g : Star u v) (h : Pointwise u v)
    (no : ¬ ∃ c, PaperBound u v c) :
    Splits (resetBit u v 0) 2 ∨ Splits (resetBit u v 0) 3 :=
  (pointwise_unbounded_iff_splits g).mp ⟨h,no⟩

namespace Observation

/-- Smooth rectangles still exclude geometric gaps when their hits
may move a bounded distance to the right. -/
theorem no_geometric_of_many {B : Nat → Bool} {R : Nat} (hb : 1 < b)
    (h : Many (fun x => ∃ t, t ≤ R ∧ B (x+t) = true)) :
    ¬ GeometricGaps B b := by
  rintro ⟨p,i,e,hp,he,miss⟩
  let L := i+(R+1)*e
  let W := b^L
  have wide : R+1 ≤ W := by
    have := Nat.le_mul_of_pos_right (R+1) he
    exact Nat.le_trans (by unfold L; omega : R+1 ≤ L) (Nat.le_of_lt (Nat.lt_pow_self hb))
  have high : 1 < b^e := Nat.pow_lt_pow_right hb he
  obtain ⟨D,find⟩ := SmoothPrefix.cover high (Nat.mul_pos hp (by omega : 0 < W))
  obtain ⟨x,big,square⟩ := h D (p*W)
  obtain ⟨j,r,k,hj,hr,lo,hi⟩ := find x (by omega)
  obtain ⟨t,ht,yes⟩ := square j r hj hr
  let U := (b^e)^k
  let z := 2^j*3^r*x+t
  have eq : b^(i+(R+1+k)*e) = W*U := by
    rw [Nat.add_mul,← Nat.add_assoc,Nat.mul_comm k e,Nat.pow_add,Nat.pow_mul]
  have start : b^(i+(R+1+k)*e)*p ≤ z := by
    rw [eq,show W*U*p = p*W*(b^e)^k by unfold U; ac_rfl]
    unfold z
    omega
  have last : z < b^(i+(R+1+k)*e)*p + b^(i+(R+1+k)*e) := by
    rw [eq,show W*U*p = p*W*(b^e)^k by unfold U; ac_rfl]
    rw [Nat.succ_mul] at hi
    have room := Nat.mul_le_mul_right U wide
    rw [Nat.succ_mul] at room
    have := Nat.le_mul_of_pos_right R (Nat.pow_pos (n := k) (by omega : 0 < b^e))
    unfold U z at *
    omega
  have bad := miss (R+1+k) (z-b^(i+(R+1+k)*e)*p) (by omega)
  rw [Nat.add_sub_of_le start] at bad
  exact Bool.false_ne_true (bad.symm.trans yes)

theorem Deep.no_geometric (h : Deep u v) (g : Star u v) (hb : 1 < b) :
    ¬ GeometricGaps (resetBit u v 0) b := by
  apply no_geometric_of_many (R := offset u) hb
  intro D A
  obtain ⟨x,large,copies⟩ := (deep_iff g).mp h D A
  refine ⟨x,large,?_⟩
  intro i j hi hj
  refine ⟨offset u,Nat.le_refl _,?_⟩
  have win := reset g ((copies _ _ hi hj).signal g)
  have le : cost u ≤ width u := by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [resetBit,resets_iff g,reset_iff g]
  exact ((reset_iff g).mp win).extend (Nat.le_refl _) (by omega)

theorem Deep.bound_iff_scale_rule (h : Deep u v) (g : Star u v) (hb : 1 < b) :
    (∃ c, PaperBound u v c) ↔ ScaleRule (resetBit u v 0) b := by
  rw [bound_iff_reset g,bounded_iff_one_rule hb]
  exact ⟨And.right,fun rule => ⟨h.no_geometric g hb,rule⟩⟩

theorem Deep.splits (h : Deep u v) (g : Star u v) (hb : 1 < b)
    (no : ¬ ∃ c, PaperBound u v c) : Splits (resetBit u v 0) b :=
  not_rule_iff.mp fun rule => no ((h.bound_iff_scale_rule g hb).mpr rule)

theorem Deep.automatic_reset (h : Deep u v) (g : Star u v)
    (aut : Gaps.Automatic (resetBit u v 0)) : ∃ c, PaperBound u v c := by
  obtain ⟨b,_,hb,M,reads⟩ := aut
  rcases M.dichotomy hb reads with bound|gap
  · exact ⟨_,bound_of_reset g bound⟩
  exact False.elim (h.no_geometric g hb gap)

end Observation
end IMark.Long.Rank
