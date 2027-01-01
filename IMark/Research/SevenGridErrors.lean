import IMark.Research.SevenGridJoint
import IMark.Research.CrossChoice

/-!
# Simultaneous mistakes from one common initial word

The first game uses initial values 0,0,0,1 and the second uses the first
three of them. For a square of side k+5 the two predictions are wrong
together at 2^(k+1)-1 specified heaps on one arithmetic progression.
-/

namespace IMark.Long.SevenGrid

open GrowthSquare Tracks

variable {x k a n R j u v : Nat} {f : Nat → Nat}

/-- Both traces report a loss at the indicated heaps although both true
games are winning. The first four predicted outcomes agree. -/
def Shared (a R : Nat) : Prop :=
  ∃ f g, Legal 1 4 a f ∧ Legal 2 3 a g ∧
    f a=0 ∧ f (a+1)=0 ∧ f (a+2)=0 ∧ f (a+3)=1 ∧
    g a=0 ∧ g (a+1)=0 ∧ g (a+2)=0 ∧ g (a+3) ≠ 0 ∧
    ∀ j, j ≤ R →
      let y := a+2+5*j
      f y=0 ∧ g y=0 ∧ value 1 4 y ≠ 0 ∧ value 2 3 y ≠ 0

private theorem carry (s : Rank.Star u v) (h : Grid.Corridor u v n R)
    (hf : Follows u v a f) (e : n=a+2+5*R) (z : f (a+2)=0)
    (extra : f (a+3) ≠ 0) (hj : j ≤ R) :
    f (a+2+5*j)=0 ∧ value u v (a+2+5*j) ≠ 0 := by
  have d : u+v=5 := by unfold Rank.Star at s; omega
  have trueVal := h.2 (a+2+5*j) (R-j) (by rw [d];omega) (by omega)
  refine ⟨?_,trueVal⟩
  clear trueVal
  induction j with
  | zero => exact z
  | succ j ih =>
    have prev := ih (by omega)
    have g := h.1 (a+2+5*(j+1)) (R-(j+1)) (by rw [d];omega) (by omega)
    apply (zero_iff hf (by have := s.pos; omega)).mpr
    refine ⟨?_,?_,g⟩
    · by_cases lo : a+v ≤ a+2+5*(j+1)-v
      · intro bad
        apply ((zero_iff hf lo).mp bad).2.1
        rwa [show a+2+5*(j+1)-v-u=a+2+5*j by omega]
      rw [show a+2+5*(j+1)-v=a+3 by unfold Rank.Star at s; omega]
      exact extra
    · intro bad
      have := s.pos
      apply ((zero_iff hf (by omega)).mp bad).1
      rwa [show a+2+5*(j+1)-u-v=a+2+5*j by omega]

theorem shared_of_corridors (ha : 4 ≤ a) (e : n=a+2+5*R)
    (p : Grid.Corridor 1 4 n R) (q : Grid.Corridor 2 3 n R) : Shared a R := by
  let f := Cross.Restart.probe 1 4 a 14
  let g := guess 2 3 a 0
  have lf : Legal 1 4 a f := Cross.Restart.legal (.inl ⟨rfl,rfl⟩) ha 14
  have lg : Legal 2 3 a g := guess_legal (by decide) (by decide) (by omega) (by decide)
  have f0 : f a=0 := by
    unfold f
    rw [Cross.Restart.probe,ite_eq_right (by omega),show a+4-1-a=3 by omega]
    decide
  have f1 : f (a+1)=0 := by
    unfold f
    rw [Cross.Restart.probe,ite_eq_right (by omega),show a+4-1-(a+1)=2 by omega]
    decide
  have f2 : f (a+2)=0 := by
    unfold f
    rw [Cross.Restart.probe,ite_eq_right (by omega),show a+4-1-(a+2)=1 by omega]
    decide
  have f3 : f (a+3)=1 := by
    unfold f
    rw [Cross.Restart.probe,ite_eq_right (by omega),show a+4-1-(a+3)=0 by omega]
    decide
  have g0 : g a=0 := by unfold g; rw [guess,ite_eq_right (by omega)]
  have g1 : g (a+1)=0 := by unfold g; rw [guess,ite_eq_right (by omega)]
  have g2 : g (a+2)=0 := by unfold g; rw [guess,ite_eq_right (by omega)]
  have g3 : g (a+3) ≠ 0 := by
    intro z
    apply ((zero_iff lg.1 (by omega)).mp z).1
    rwa [Nat.add_sub_cancel]
  refine ⟨f,g,lf,lg,f0,f1,f2,f3,g0,g1,g2,g3,?_⟩
  intro j hj
  obtain ⟨a1,a2⟩ := carry (.inl ⟨rfl,rfl⟩) p lf.1 e f2 (by omega) hj
  obtain ⟨b1,b2⟩ := carry (.inr ⟨rfl,rfl⟩) q lg.1 e g2 g3 hj
  exact ⟨a1,b1,a2,b2⟩

def start (x k : Nat) := top x k - 5*Grid.radius k - 2

theorem location (hx : 0 < x) (k : Nat) :
    4 ≤ start x k ∧ top x k = start x k+2+5*Grid.radius k := by
  have h := Grid.radius_eq k
  rw [Nat.pow_succ] at h
  have e := Nat.pow_le_pow_left (by decide : 2 ≤ 6) k
  have t := Nat.le_mul_of_pos_right (6^k) hx
  unfold start
  rw [top_eq,show 6^k*(36*x)=36*(6^k*x) by ac_rfl]
  omega

theorem simultaneous (hx : 0 < x) (h : Everywhere Together x (k+5)) :
    Shared (start x k) (Grid.radius k) := by
  obtain ⟨p,q⟩ := both h
  obtain ⟨lo,e⟩ := location hx k
  exact shared_of_corridors lo e
    (Grid.corridor (by decide) (by decide) Grid.good_five (top_dvd _ _)
      (clear (.inl ⟨rfl,rfl⟩) hx p))
    (Grid.corridor (by decide) (by decide) Grid.good_five (top_dvd _ _)
      (clear (.inr ⟨rfl,rfl⟩) hx q))

theorem JointWeight.mistakes {allowed : Nat → Prop} (h : JointWeight allowed) (k : Nat) :
    ∃ a, 4 ≤ a ∧ allowed ((a+2+5*Grid.radius k)%5) ∧ Shared a (Grid.radius k) := by
  obtain ⟨x,hx,r,p⟩ := (joint_iff allowed).mp h (k+5)
  obtain ⟨l,e⟩ := location hx k
  exact ⟨start x k,l,by rwa [← e,top_mod],simultaneous hx p⟩

theorem Shared.lower (h : Shared a R) {c : Nat}
    (b : PaperBound 1 4 c ∨ PaperBound 2 3 c) : 5*R+3 ≤ c := by
  obtain ⟨f,g,lf,lg,_,_,_,_,_,_,_,_,bad⟩ := h
  obtain ⟨z1,z2,w1,w2⟩ := bad R (Nat.le_refl _)
  apply Nat.le_of_not_gt
  intro small
  rcases b with b|b
  · exact w1 ((b.tail (by decide) (by decide) lf (real_legal (by decide) (by decide) a)
      (m := a+2+5*R) (by omega)).symm.trans z1)
  · exact w2 ((b.tail (by decide) (by decide) lg (real_legal (by decide) (by decide) a)
      (m := a+2+5*R) (by omega)).symm.trans z2)

theorem JointWeight.no_bound {allowed : Nat → Prop} (h : JointWeight allowed) (c : Nat) :
    ¬ PaperBound 1 4 c ∧ ¬ PaperBound 2 3 c := by
  obtain ⟨_,_,_,p⟩ := h.mistakes c
  have := depth c
  exact ⟨fun q => by have := p.lower (.inl q); omega,fun q => by have := p.lower (.inr q); omega⟩

end IMark.Long.SevenGrid
