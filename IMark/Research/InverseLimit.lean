import IMark.Research.InverseReset
import IMark.Research.Transfer14
import IMark.Research.Transfer23

/-!
# A compactness criterion for the two starred games

Nonuniformity is equivalent to a single genuinely realizable limit
grid with a competing trace on its base row. The trace can be chosen
to differ in every window of v consecutive offsets. To place a centre
inside the bad interval, we allow the extra multiplier q to vary.
For the implication from a witness to nonuniformity any prescribed
family of multipliers is sufficient.
-/

namespace IMark.Long.Inverse

open Rank

variable {u v K n q t x a m : Nat} {X : Plane} {p : Nat → Bool} {Q : Nat → Prop}

def Trace (u v : Nat) (X : Plane) (p : Nat → Bool) :=
  ∀ t, Rule u v (gate X 0 0) p t

def Split (u v : Nat) (X : Plane) (p : Nat → Bool) :=
  Trace u v X p ∧ ∀ t, ∃ k, k < v ∧ p (t+k) ≠ X 0 0 (t+k)

theorem Limit.unique_trace (a : Limit u v Q X) (g : Star u v)
    (uniform : ∃ c, PaperBound u v c) (trial : Trace u v X p) :
    p = X 0 0 := by
  obtain ⟨c,bound⟩ := uniform
  funext t
  exact a.resolves g bound 0 0 t _ _ (fun r _ _ => trial r)
    (fun r _ _ => a.law g 0 0 r) 0 (by have := g.pos;omega)

theorem Limit.no_bound (a : Limit u v Q X) (g : Star u v) (split : Split u v X p) :
    ¬∃ c, PaperBound u v c := by
  intro bound
  obtain ⟨k,_,ne⟩ := split.2 1
  exact ne (congrFun (a.unique_trace g bound split.1) _)

private theorem far (g : Star u v) (no : ¬∃ c, PaperBound u v c) (L : Nat) :
    ∃ a m p, a+L ≤ m ∧ Rank.Tracks u v a (block u v 0) p ∧
      p m ≠ bit 0 (value u v) m := by
  apply Classical.byContradiction
  intro none
  have agree (a p) (hp : Rank.Tracks u v a (block u v 0) p) (m) (hm : a+L ≤ m) :
      p m = bit 0 (value u v) m :=
    Classical.byContradiction fun ne => none ⟨a,m,p,hm,hp,ne⟩
  have sync : Sync u v L (block u v 0) := fun a p r hp hr m hm =>
    (agree a p hp m hm).trans (agree a r hr m hm).symm
  apply no
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bound_iff_zero14.mpr ⟨L,sync⟩
  exact bound_iff_zero23.mpr ⟨L,sync⟩

private theorem mismatch (g : Star u v)
    (hp : Rank.Tracks u v a (block u v 0) p)
    (ne : p m ≠ bit 0 (value u v) m) (lo : a+v+t ≤ x) (hi : x ≤ m) :
    ∃ k, k < v ∧ p (x-(t+k)) ≠ bit 0 (value u v) (x-(t+k)) := by
  apply Classical.byContradiction
  intro none
  let b := x+1-(t+v)
  have := g.pos
  have truth := zero_tracks (real_follows g.pos.1 g.pos.2 a)
  have agree (j : Nat) (jb : b ≤ j) : p j = bit 0 (value u v) j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : j < b+v
      · apply Classical.byContradiction
        intro bad
        refine none ⟨x-t-j,by unfold b at *;omega,?_⟩
        rwa [show x-(t+(x-t-j)) = j by unfold b at *;omega]
      have late : a+v ≤ j := by unfold b at *;omega
      rw [hp j late,truth j late,ih (j-u) (by omega) (by omega),
        ih (j-v) (by omega) (by omega)]
  exact ne (agree m (by unfold b;omega))

private def Witness (u v K : Nat) (D : Sample) :=
  (∃ n q, 2*K+1 ≤ n ∧ 0 < q ∧ D.grid = picture u v n q) ∧
  ∀ t, t ≤ K → Rule u v (gate D.grid 0 0) D.trial t ∧
    ∃ k, k < v ∧ D.trial (t+k) ≠ D.grid 0 0 (t+k)

private theorem sample (g : Star u v) (no : ¬∃ c, PaperBound u v c) (K : Nat) :
    ∃ D, Witness u v K D := by
  let n := 2*(K+1)+1
  let d := 5*6^n
  have size : 0 < d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  obtain ⟨a,m,p,late,hp,ne⟩ := far g no (v+K+d)
  let q := (a+v+K)/d+1
  let x := center n q 0 0
  have hq : 0 < q := Nat.zero_lt_succ _
  have lo : a+v+K ≤ x := by
    rw [show x=d*q by exact origin n q]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ size)
  have hi : x ≤ m := by
    rw [show x=d*q by exact origin n q]
    unfold q
    rw [Nat.mul_succ]
    have := Nat.mul_div_le (a+v+K) d
    omega
  refine ⟨⟨picture u v n q,fun t => p (x-t)⟩,⟨n,q,by unfold n;omega,hq,rfl⟩,?_⟩
  intro t ht
  refine ⟨?_,mismatch g hp ne (by omega : a+v+t ≤ x) hi⟩
  have fits : Fits u v (K+1) n q (picture u v n q) := fun _ _ _ _ _ _ => rfl
  have input := fits.input (Nat.le_refl _) hq (by simp : (0:Int).natAbs < K+1)
    (by simp : (0:Int).natAbs < K+1) (by omega : t ≤ K+1)
  have step := hp (x-t) (by omega)
  rw [Nat.sub_sub,Nat.sub_sub] at step
  change block u v 0 (x-t) = _ at input
  rw [input] at step
  exact step

/-- All finite sets of cells and trial bits are taken on the same
sequence of growing, highly divisible centres. -/
theorem witness (g : Star u v) (no : ¬∃ c, PaperBound u v c) :
    ∃ X p, Real u v X ∧ Split u v X p := by
  let D := fun K => Classical.choose (sample g no K)
  have w (K : Nat) : Witness u v K (D K) := Classical.choose_spec (sample g no K)
  obtain ⟨L,lim⟩ := compact D
  have real : Real u v L.grid := by
    intro K
    obtain ⟨N,le,box⟩ := lim K K
    obtain ⟨n,q,hn,hq,eq⟩ := (w N).1
    refine ⟨n,q,by omega,hq,trivial,?_⟩
    intro i j t hi hj ht
    exact eq ▸ (box i j t hi hj ht).1
  have both (t : Nat) : Rule u v (gate L.grid 0 0) L.trial t ∧
      ∃ k, k < v ∧ L.trial (t+k) ≠ L.grid 0 0 (t+k) := by
    obtain ⟨N,le,box⟩ := lim (t+v+1) t
    obtain ⟨rule,k,hk,ne⟩ := (w N).2 t le
    have := g.pos
    have eq (z : Nat) (hz : z ≤ t+v+1) :=
      box 0 0 z (by simp) (by simp) hz
    refine ⟨?_,k,hk,?_⟩
    · unfold Rule gate at rule ⊢
      rw [(eq t (by omega)).2,(eq (t+u) (by omega)).2,(eq (t+v) (by omega)).2,
        (box (0-1) 0 (t/2) (by omega) (by omega) (by omega)).1,
        (box 0 (0-1) (t/3) (by omega) (by omega) (by omega)).1] at rule
      exact rule
    rwa [(eq _ (by omega : t+k ≤ t+v+1)).1,(eq _ (by omega : t+k ≤ t+v+1)).2] at ne
  exact ⟨L.grid,L.trial,real,fun t => (both t).1,fun t => (both t).2⟩

theorem no_bound_iff (g : Star u v) :
    (¬∃ c, PaperBound u v c) ↔ ∃ X p, Real u v X ∧ Split u v X p :=
  ⟨witness g,fun ⟨_,_,real,split⟩ => real.no_bound g split⟩

theorem uniform_iff (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
      ∀ X p, Real u v X → Trace u v X p → p = X 0 0 := by
  refine ⟨fun h _ _ a b => a.unique_trace g h b,?_⟩
  intro unique
  apply Classical.byContradiction
  intro no
  obtain ⟨X,p,a,b⟩ := witness g no
  obtain ⟨k,_,ne⟩ := b.2 1
  exact ne (congrFun (unique X p a b.1) _)

end IMark.Long.Inverse
