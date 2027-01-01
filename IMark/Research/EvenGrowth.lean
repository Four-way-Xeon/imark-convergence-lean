import IMark.Research.ThirdFinite

/-!
# Two even steps, using odd heaps only

When three does not divide the sum w, a run of H winning heaps
at distance w makes the zero indicator nondecreasing on a run of
length 3H. A long prefix of wins or a translated suffix of losses
can therefore restart the construction.
-/

namespace IMark.Long.EvenOrbit

open Tracks
open ThirdOrbit (Winning Losing)

variable {u v x y H j c : Nat}

structure Game (u v : Nat) : Prop where
  pos : 0 < u
  lt : u < v
  eu : 2 ∣ u
  ev : 2 ∣ v
  free : ¬ 3 ∣ u+v

structure Run (u v x H : Nat) : Prop where
  odd : x%2 = 1
  win : Winning u v x H

structure Full (u v x H : Nat) : Prop where
  odd : x%2 = 1
  lose : Losing u v x H

theorem Game.odd (g : Game u v) (o : x%2 = 1) (j : Nat) :
    (3*x+j*(u+v))%2 = 1 := by
  have := Nat.dvd_mul_left_of_dvd (Nat.dvd_add g.eu g.ev) j
  omega

theorem Run.free (h : Run u v x H) (g : Game u v) (hj : j < 3*H) :
    0 ∉ divValues u v (3*x+j*(u+v)) := by
  intro gate
  rcases gate_cases gate with ⟨_,_⟩|⟨three,z⟩
  · have := g.odd h.odd j
    omega
  have dj : j%3 = 0 := by
    have f := g.free
    have mod := Nat.mul_mod j (u+v) 3
    have e : (u+v)%3 = 1 ∨ (u+v)%3 = 2 := by omega
    rcases e with a|a <;> rw [a] at mod <;> omega
  have eq : (3*x+j*(u+v))/3 = x+j/3*(u+v) := by
    have e := congrArg (· * (u+v)) (show j = 3*(j/3) by omega)
    rw [Nat.mul_assoc] at e
    omega
  rw [eq] at z
  exact h.win (j/3) (by omega) z

private theorem Run.monotone (h : Run u v x H) (g : Game u v)
    {i : Nat} (le : i ≤ j) (hj : j < 3*H) (z : value u v (3*x+i*(u+v)) = 0) :
    value u v (3*x+j*(u+v)) = 0 := by
  induction j with
  | zero => rwa [show i = 0 by omega] at z
  | succ j ih =>
    by_cases e : i = j+1
    · rwa [e] at z
    have a := ih (by omega) (by omega)
    have b := h.free g hj
    rw [Nat.succ_mul j,← Nat.add_assoc] at b ⊢
    exact (real_step g.pos g.lt a).2.2.mpr b

theorem Run.grow (h : Run u v x H) (g : Game u v) (pos : 0 < H) :
    ∃ y, Run u v y (H+1) := by
  by_cases mid : value u v (3*x+H*(u+v)) = 0
  · refine ⟨3*x+H*(u+v)+u,⟨by have := g.odd h.odd H;have := g.eu;omega,?_⟩⟩
    intro k hk
    rw [Nat.add_right_comm _ u,Nat.add_assoc (3*x),← Nat.add_mul]
    exact add_u_ne g.pos (h.monotone g (by omega) (by omega) mid)
  refine ⟨3*x,⟨by have := h.odd;omega,?_⟩⟩
  intro k hk z
  exact mid (h.monotone g (by omega) (by omega) z)

theorem many (g : Game u v) (H : Nat) : ∃ x, Run u v x (H+1) := by
  induction H with
  | zero =>
    by_cases z : value u v 1 = 0
    · refine ⟨1+u,⟨by have := g.eu;omega,?_⟩⟩
      intro k hk
      simpa only [show k = 0 by omega,Nat.zero_mul,Nat.add_zero] using add_u_ne g.pos z
    refine ⟨1,⟨rfl,?_⟩⟩
    intro k hk
    simpa only [show k = 0 by omega,Nat.zero_mul,Nat.add_zero] using z
  | succ H ih =>
    obtain ⟨x,h⟩ := ih
    exact h.grow g (by omega)

theorem Run.triple (h : Run u v x H) (g : Game u v)
    (bound : PaperBound u v c) (large : c+2 ≤ H) :
    Full u v (3*x+(c+1)*(u+v)) H := by
  refine ⟨g.odd h.odd _,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro notZero
  let n := 3*x+(1+i)*(u+v)
  have last : value u v (n+c*(u+v)) ≠ 0 := by
    unfold n
    rw [Nat.add_assoc,← Nat.add_mul,show 1+i+c=c+1+i by omega,Nat.add_mul (c+1),
      ← Nat.add_assoc]
    exact notZero
  have hn : v ≤ n+1 := by unfold n;rw [Nat.add_mul,Nat.one_mul];omega
  have clean (k : Nat) (_ : 0 < k) (hk : k ≤ c) : 0 ∉ divValues u v (n+k*(u+v)) := by
    unfold n
    rw [Nat.add_assoc,← Nat.add_mul]
    apply h.free g
    omega
  have clash := track_bound g.pos g.lt bound hn clean last
  have le := Nat.le_mul_of_pos_right c (Nat.add_pos_left g.pos v)
  have := g.lt
  omega

theorem Full.runs (h : Full u v x H) (g : Game u v) :
    Run u v (x+u) H ∧ Run u v (x+v) H := by
  have odd := h.odd
  refine ⟨⟨by have := g.eu;omega,?_⟩,⟨by have := g.ev;omega,?_⟩⟩
  · intro i hi
    rw [Nat.add_right_comm]
    exact add_u_ne g.pos (h.lose i hi)
  intro i hi
  rw [Nat.add_right_comm]
  exact add_v_ne (Nat.lt_trans g.pos g.lt) (h.lose i hi)

end IMark.Long.EvenOrbit
