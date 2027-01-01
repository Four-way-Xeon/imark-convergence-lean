import IMark.Research.Transfer14BandPumpBook14
import IMark.Research.Transfer14BandPumpBook23
import IMark.Research.Transfer14BandPumpModel

/-!
# Backward propagation along a band of arbitrary length

The half row has two prescribed zeros per 15 heaps for (1,4) and
four for (2,3). There is a fixed margin at each end. At the top,
a zero in the progression starting at 108h+10 forces every previous
term of the progression to be zero. This holds for *any* prediction.

For the legal prediction initialized with ones the entire progression
therefore stays nonzero. A true hit is a quantitative obstruction
to uniform convergence, regardless of its distance from the start.
-/

namespace IMark.Long.Train.Pump

open Tracks

variable {u v h L i j k c : Nat} {f : Nat → Nat}

def Guard (u v h L : Nat) : Prop :=
  ∀ t, 45 ≤ t → 2*t ≤ 720+5*L → Slot u t → value u v (54*h+t-60) = 0

def spot (h j : Nat) := 108*h+10+5*j

private theorem impossible (x : Fault) : False := by
  have model := x.models
  rcases x.game with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f] at model
    exact Game14.impossible model
  rw [e,f] at model
  exact Game23.impossible model

private theorem patch (band : Guard u v h L) (le : 108*i ≤ L) :
    Patch u v (h+5*i) := by
  intro t hl ht hs
  have shifted : Slot u (270*i+t) := by
    unfold Slot at *
    rw [show (270*i+t)%15 = t%15 by omega]
    exact hs
  rw [show 54*(h+5*i)+t-60 = 54*h+(270*i+t)-60 by omega]
  exact band _ (by omega) (by omega) shifted

theorem back (g : Rank.Star u v) (hh : 5 ≤ h) (band : Guard u v h L)
    (hf : Follows u v (108*h) f) (hj : j < L) (z : f (spot h (j+1)) = 0) :
    f (spot h j) = 0 := by
  apply Classical.byContradiction
  intro no
  let b := j/108
  let t := j%108+1
  have hb : 108*b ≤ L := by unfold b; omega
  have bound : t ≤ 108 := by unfold t; omega
  have ht : 0 < t := by unfold t; omega
  apply impossible
  refine ⟨u,v,g,h+5*b,by omega,patch band hb,f,?_,t,bound,?_,?_,by omega⟩
  · exact fun m hm => hf m (by omega)
  · rwa [show 108*(h+5*b)+10+5*t = spot h (j+1) by unfold spot b t; omega]
  · intro _
    rwa [show 108*(h+5*b)+5+5*t = spot h j by unfold spot b t; omega]

theorem pump (g : Rank.Star u v) (hh : 5 ≤ h) (band : Guard u v h L)
    (hf : Follows u v (108*h) f) (hk : k ≤ L) (z : f (spot h k) = 0)
    (hj : j ≤ k) : f (spot h j) = 0 := by
  induction k with
  | zero => rwa [show j = 0 by omega]
  | succ k ih =>
    by_cases eq : j = k+1
    · rwa [eq]
    exact ih (by omega) (back g hh band hf (by omega) z) (by omega)

theorem true_band (g : Rank.Star u v) (hh : 5 ≤ h) (band : Guard u v h L)
    (hk : k ≤ L) (z : value u v (spot h k) = 0) (hj : j ≤ k) : value u v (spot h j) = 0 :=
  pump g hh band (real_follows g.pos.1 g.pos.2 _) hk z hj

theorem misses (g : Rank.Star u v) (hh : 5 ≤ h) (band : Guard u v h L)
    (hk : k ≤ L) : guess u v (108*h) 1 (spot h k) ≠ 0 := by
  intro z
  have cap : v ≤ 4 := by unfold Rank.Star at g; omega
  have hf := (guess_legal g.pos.1 g.pos.2 (a := 108*h) (by omega) (by decide : 1 ≤ 1)).1
  have base := pump g hh band hf hk z (Nat.zero_le k)
  have hp : Patch u v h := by simpa using patch (i := 0) band (by omega)
  apply impossible
  refine ⟨u,v,g,h,hh,hp,_,hf,0,by decide,base,by omega,?_⟩
  intro _ i hi
  rw [guess,ite_eq_right (by omega)]
  decide

theorem delay (g : Rank.Star u v) (hc : PaperBound u v c) (hh : 5 ≤ h)
    (band : Guard u v h L) (hk : k ≤ L) (z : value u v (spot h k) = 0) : 10+5*k < c := by
  have cap : v ≤ 4 := by unfold Rank.Star at g; omega
  apply Nat.lt_of_not_ge
  intro le
  have hf := guess_legal g.pos.1 g.pos.2 (a := 108*h) (by omega) (by decide : 1 ≤ 1)
  exact misses g hh band hk ((hc.tail g.pos.1 g.pos.2 hf (real_legal g.pos.1 g.pos.2 _)
    (m := spot h k) (by unfold spot; omega)).trans z)

theorem no_bound_of_hits (g : Rank.Star u v)
    (hits : ∀ N, ∃ h L, 5 ≤ h ∧ N ≤ L ∧ Guard u v h L ∧ value u v (spot h L) = 0) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨_,_,hh,_,b,z⟩ := hits c
  have := delay g hc hh b (Nat.le_refl _) z
  omega

end IMark.Long.Train.Pump
