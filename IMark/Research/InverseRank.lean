import IMark.Research.InverseLimit

/-!
# A genuine inverse row has at most two traces

If three complete traces were pairwise different, their three
distinguishing offsets would fit in one finite box. Its realization
in the game would contradict the finite rank-two theorem. As a
result a splitting trace is unique, and either game has no uniform
bound exactly when some genuine limit row has exactly two traces.
-/

namespace IMark.Long.Inverse

open Rank

variable {u v x n q K : Nat} {i j : Int} {X : Plane} {Q : Nat → Prop}
  {p r s : Nat → Bool}

def Row (u v : Nat) (X : Plane) (i j : Int) (p : Nat → Bool) :=
  ∀ t, Rule u v (gate X i j) p t

/-- Read the inverse trace up to x, and continue by ordinary play
past the centre so that the finite rank bound applies. -/
private def extend (u v x : Nat) (p : Nat → Bool) (m : Nat) : Bool :=
  if 0 < u ∧ u < v ∧ x < m then
    !(block u v 0 m || extend u v x p (m-u) || extend u v x p (m-v))
  else p (x-m)
termination_by m
decreasing_by all_goals omega

private theorem Fits.play (a : Fits u v K n q X) (g : Star u v)
    (hn : 2*K+1 ≤ n) (hq : 0 < q) (hi : i.natAbs < K) (hj : j.natAbs < K)
    (row : Row u v X i j p) :
    Rank.Tracks u v (center n q i j-K) (block u v 0) (extend u v (center n q i j) p) := by
  have large := center_size (j := j) hn hq (Nat.le_of_lt hi)
  have := g.pos
  intro m le
  by_cases past : center n q i j < m
  · rw [extend,ite_eq_left ⟨g.pos.1,g.pos.2,past⟩]
  have at_m := a.input hn hq hi hj (by omega : center n q i j-m ≤ K)
  rw [show center n q i j-(center n q i j-m) = m by omega] at at_m
  rw [extend,ite_eq_right (by omega),extend,ite_eq_right (by omega),
    extend,ite_eq_right (by omega),at_m,
    show center n q i j-(m-u) = center n q i j-m+u by omega,
    show center n q i j-(m-v) = center n q i j-m+v by omega]
  exact row _

private theorem merge (g : Star u v) {b : Nat}
    (p₁ : Rank.Tracks u v b (block u v 0) p) (p₂ : Rank.Tracks u v b (block u v 0) r)
    (p₃ : Rank.Tracks u v b (block u v 0) s) : Merge p r s (b+35) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact twoTracks14 b p r s p₁ p₂ p₃
  rcases twoTracks23 b p r s p₁ p₂ p₃ with h|h|h
  · exact .inl (fun m hm => h m (by omega))
  · exact .inr (.inl (fun m hm => h m (by omega)))
  exact .inr (.inr (fun m hm => h m (by omega)))

private theorem distinct {t : Nat} (large : K < x) (room : t+35 ≤ K)
    (ne : p t ≠ r t) : ¬ Same (extend u v x p) (extend u v x r) (x-K+35) := by
  intro agree
  have eq := agree (x-t) (by omega)
  rw [extend,ite_eq_right (by omega),extend,ite_eq_right (by omega),
    show x-(x-t) = t by omega] at eq
  exact ne eq

theorem Limit.at_most_two (a : Limit u v Q X) (g : Star u v)
    (one : Row u v X i j p) (two : Row u v X i j r) (three : Row u v X i j s) :
    p = r ∨ p = s ∨ r = s := by
  by_cases h : p = r
  · exact .inl h
  by_cases e : p = s
  · exact .inr (.inl e)
  refine .inr (.inr (Classical.byContradiction fun f => ?_))
  obtain ⟨x,hx⟩ := Classical.not_forall.mp (mt funext h)
  obtain ⟨y,hy⟩ := Classical.not_forall.mp (mt funext e)
  obtain ⟨z,hz⟩ := Classical.not_forall.mp (mt funext f)
  let K := x+y+z+35+i.natAbs+j.natAbs
  obtain ⟨n,q,hn,hq,_,sample⟩ := a K
  have hi : i.natAbs < K := by unfold K;omega
  have hj : j.natAbs < K := by unfold K;omega
  have large := center_size (j := j) hn hq (Nat.le_of_lt hi)
  rcases merge g (sample.play g hn hq hi hj one) (sample.play g hn hq hi hj two)
      (sample.play g hn hq hi hj three) with l|m|r'
  · exact distinct large (by unfold K;omega) hx l
  · exact distinct large (by unfold K;omega) hy m
  exact distinct large (by unfold K;omega) hz r'

def Two (u v : Nat) (X : Plane) :=
  ∃ p, Trace u v X p ∧ p ≠ X 0 0 ∧ ∀ r, Trace u v X r → r = X 0 0 ∨ r = p

theorem Limit.two (a : Limit u v Q X) (g : Star u v) (split : Split u v X p) :
    Two u v X := by
  obtain ⟨k,_,ne⟩ := split.2 0
  have dif : p ≠ X 0 0 := fun e => ne (congrFun e _)
  refine ⟨p,split.1,dif,fun r trial => ?_⟩
  rcases a.at_most_two g (i := 0) (j := 0) trial (a.law g 0 0) split.1 with h|h|h
  · exact .inl h
  · exact .inr h
  exact False.elim (dif h.symm)

theorem two_iff (g : Star u v) :
    (¬∃ c, PaperBound u v c) ↔ ∃ X, Real u v X ∧ Two u v X := by
  constructor
  · intro no
    obtain ⟨grid,_,a,split⟩ := witness g no
    exact ⟨grid,a,a.two g split⟩
  rintro ⟨grid,a,p,play,ne,_⟩ uniform
  exact ne (a.unique_trace g uniform play)

end IMark.Long.Inverse
