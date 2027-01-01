import IMark.Research.OddOrderPointDescent

/-!
# From recurrent zeros to full pointwise convergence

After eliminating the value one on even cells every odd unit has
full value one. The two subtraction inputs of an odd multiple of
three then depend on just one earlier potentially unsettled cell,
exactly x+y steps back. A single zero on each progression provides
full agreement from which to propagate.
-/

namespace IMark.Long.OddOrder
open Tracks Sparse ThirdLayers
variable {A x y j a n t : Nat} {f : Nat → Nat}

def Fixed (A x y a n : Nat) := ∀ f, Follows (A*x) (A*y) a f →
  f (A*n) = value (A*x) (A*y) (A*n)

namespace Pair

private theorem next (g : Pair A x y j) (l : threshold A x y j a ≤ n)
    (left : Fixed A x y a (n-x)) (right : Fixed A x y a (n-y)) : Fixed A x y a n := by
  intro f hf
  have late := (g.late l).2
  rw [hf _ late,real_follows g.same.pos g.same.lt a _ late,← Nat.mul_sub_left_distrib,
    ← Nat.mul_sub_left_distrib,left f hf,right f hf]

private theorem zero_tail (g : Pair A x y j) (p : Point (A*x) (A*y)) (a : Nat) :
    ∃ s, ∀ f, Follows (A*x) (A*y) a f → ∀ n, s ≤ n → Z A x y n → f (A*n)=0 := by
  obtain ⟨c,cap⟩ := p (a+A*y)
  refine ⟨a+A*y+c,?_⟩
  intro f hf n l z
  have legal : Legal (A*x) (A*y) (a+A*y) f := by
    refine ⟨fun i hi => hf i (by omega),?_⟩
    intro i hi _
    have mexsize (s : List Nat) : mex s ≤ s.length := by
      have sub : List.range (mex s) ⊆ s := fun _ h => mem_of_lt_mex (List.mem_range.mp h)
      simpa using List.nodup_range.length_le_of_subset sub
    have := g.same.lt
    rw [hf _ hi]
    apply Nat.le_trans (mexsize _)
    simp [moves,IMark.moves,divValues,g.same.pos,show 0<A*y by have := g.same.pos;omega,
      show A*x≤i by omega,show A*y≤i by omega]
  exact (cap _ _ legal (real_legal g.same.pos g.same.lt _) _
    (Nat.le_trans l (Nat.le_mul_of_pos_left n g.size))).mpr z

private theorem units (g : Pair A x y j)
    (none : ∀ f, Follows (A*x) (A*y) a f → ∀ n, t ≤ n → 2 ∣ n → f (A*n)≠1)
    (l : t+threshold A x y j a+y ≤ n) (o : ¬2 ∣ n) (d : ¬3 ∣ n) : Fixed A x y a n := by
  have := g.facts
  have one (f : Nat → Nat) (hf : Follows (A*x) (A*y) a f) : f (A*n) = 1 :=
    g.odd_unit hf (g.late (by omega)) o d (none f hf _ (by omega) (by omega))
      (none f hf _ (by omega) (by omega))
  exact fun f hf => (one f hf).trans (one _ (real_follows g.same.pos g.same.lt a)).symm

theorem top_fixed (g : Pair A x y j) (recurs : Recurring A x y) (odd : OddStop A x y)
    (even : EvenStop A x y (ThirdLayers.start (A*x) (A*y) (j+1))) (a : Nat) :
    ∃ b, ∀ n, b ≤ n → Fixed A x y a n := by
  obtain ⟨s,out⟩ := g.zero_tail (g.point_iff.mpr recurs) a
  obtain ⟨t,none⟩ := g.even_not_one even out
  let L := s+t+threshold A x y j a+2*y
  have := g.facts
  have reach (r : Nat) (l : L ≤ r) (row : r%6=3) : ∃ i, Fixed A x y a (r+i*(x+y)) := by
    obtain ⟨i,z⟩ := odd r row
    refine ⟨i,?_⟩
    unfold L at l
    have yes (n : Nat) (size : s≤n) (z : Z A x y n) : Fixed A x y a n :=
      fun f hf => (out f hf n size z).trans (Eq.symm z)
    dsimp only at z
    rcases z with z|⟨p,q⟩
    · exact yes _ (by omega) z
    exact g.next (by omega) (yes _ (by omega) p) (yes _ (by omega) q)
  have step (r : Nat) (l : L ≤ r) (row : r%6=3) (fixed : Fixed A x y a r) :
      Fixed A x y a (r+(x+y)) := by
    unfold L at l
    have fx : Fixed A x y a (r+x) :=
      g.next (by omega) (by rwa [Nat.add_sub_cancel])
        (g.units none (by omega) (by omega) (by omega))
    have fy : Fixed A x y a (r+y) :=
      g.next (by omega) (g.units none (by omega) (by omega) (by omega))
        (by rwa [Nat.add_sub_cancel])
    exact g.next (by omega) (by rwa [show r+(x+y)-x=r+y by omega])
      (by rwa [show r+(x+y)-y=r+x by omega])
  obtain ⟨b,h⟩ := eventually (P:=Fixed A x y a) (m:=x+y) (d:=6)
    (by omega) (by omega) reach step
  have odd (r : Nat) (l : b+L ≤ r) (o : ¬2 ∣ r) : Fixed A x y a r := by
    by_cases d : 3 ∣ r
    · exact h r (by omega) (by omega)
    exact g.units none (by unfold L at l;omega) o d
  refine ⟨b+L+y,?_⟩
  intro n hn
  by_cases e : 2 ∣ n
  · exact g.next (by unfold L at hn;omega)
      (odd _ (by omega) (by omega)) (odd _ (by omega) (by omega))
  exact odd _ (by omega) e

theorem pointwise_of_stops (g : Pair A x y j) (recurs : Recurring A x y) (odd : OddStop A x y)
    (even : EvenStop A x y (ThirdLayers.start (A*x) (A*y) (j+1))) :
    Rank.Pointwise (A*x) (A*y) := by
  intro a
  obtain ⟨b,h⟩ := g.top_fixed recurs odd even a
  refine ⟨A*b+a+ThirdLayers.start (A*x) (A*y) (j+1)+4*(A*y),?_⟩
  intro f hf n l
  by_cases d : A ∣ n
  · obtain ⟨t,rfl⟩ := d
    exact h t (Nat.le_of_mul_le_mul_left (by omega) g.size) f hf
  exact outside g.same (k := j)
    (by rw [←g.power]; exact Nat.dvd_mul_right _ _)
    (by rw [←g.power]; exact Nat.dvd_mul_right _ _) hf
    (by rwa [←g.power]) (by omega)

/-- This direction does not require relative primality. -/
theorem pointwise_of_live (g : Pair A x y j) (nine : ¬9 ∣ x+y) (live : Live A x y) :
    Rank.Pointwise (A*x) (A*y) := by
  apply g.pointwise_of_stops (g.of_live nine live)
  · intro n row
    obtain ⟨i,z⟩ := live n row
    exact ⟨i,.inl z⟩
  intro n l row
  obtain ⟨i,z⟩ := g.even_future g.prior nine live row l
  exact ⟨i,.inl z⟩

end Pair
end IMark.Long.OddOrder
