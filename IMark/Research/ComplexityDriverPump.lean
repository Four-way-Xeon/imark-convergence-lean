import IMark.Research.ComplexityDriverTree
import IMark.Research.Complexity

/-!
# A polynomial level cutoff for synchronization driven by digit automata

Let N be the number of digit states and M the number of memory states.
Starting with one nonsynchronizing block at level
`(M-1) * (N + N² + N³)`, extract a constant-rank subtree, then a root
on a cycle of length p at most N. A path to any digit state can be
shortened to length below Np preserving its residue modulo p. The two
extreme paths at any digit boundary can jointly be shortened to below
N²p, again preserving residue. Thus every compatibility test needed to
extend the tree by p levels is witnessed inside the original tree. This
yields a geometric progression of nonsynchronizing blocks.
-/

namespace IMark.Driven

open Endo IMark.Gaps IMark.Long.Complexity

/-- A sufficient suffix length in terms of explicit automaton sizes. -/
def cutoff (N M : Nat) : Nat := (M-1) * (N + (N*N + N*N*N))

namespace Driver

variable {b N M i j n d k H r p t : Nat} {x y z : Fin N} (T : Driver b N M)

/-- Shortening two deterministic paths simultaneously, preserving their
endpoints and the common length modulo p. -/
theorem short_pair (x y : Fin N) (hp : 0 < p) (n : Nat) :
    ∃ m t, m < N*N*p ∧ n = m+t*p ∧
      T.edge (b-1) n x = T.edge (b-1) m x ∧ T.edge 0 n y = T.edge 0 m y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n < N*N*p
    · exact ⟨n,0,hs,by simp,rfl,rfl⟩
    let f (i : Nat) : Fin (N*N) :=
      ⟨(T.edge (b-1) (i*p) x).val + N * (T.edge 0 (i*p) y).val,
        pair_lt (T.edge (b-1) (i*p) x).isLt (T.edge 0 (i*p) y).isLt⟩
    obtain ⟨a,c,hac,hc,e⟩ := collision f
    obtain ⟨hl,hr⟩ := pair_unique (T.edge (b-1) (a*p) x).isLt
      (T.edge (b-1) (c*p) x).isLt (congrArg Fin.val e)
    have hlt := Nat.mul_lt_mul_of_pos_right hac hp
    have hle := Nat.mul_le_mul_right p hc
    obtain ⟨m,t,hm,he,el,er⟩ := ih (a*p+(n-c*p)) (by omega)
    have h₁ {u : Fin N} {i : Nat} (h : T.edge i (a*p) u = T.edge i (c*p) u) :
        T.edge i n u = T.edge i (a*p+(n-c*p)) u := by
      rw [edge_add, h, ← edge_add, Nat.add_sub_of_le (by omega : c*p ≤ n)]
    refine ⟨m,t+(c-a),hm,?_,(h₁ (Fin.ext hl)).trans el,(h₁ (Fin.ext hr)).trans er⟩
    rw [Nat.add_mul, Nat.sub_mul]
    omega

/-- A short subtree at the right phase already occurs in the original tree. -/
theorem local_flat (h : T.Flat k r H x) (hp : 0 < p) (cy : T.A.Walk p x x)
    (w : T.A.Walk d x y) (phase : d+j = H+t*p) (size : j+N*p ≤ H) :
    T.Flat k r j y := by
  obtain ⟨m,s,hm,he,hw⟩ := T.A.shorten w hp
  refine T.flat_down h (T.A.join (T.A.repeat_cycle cy (s-t)) hw) ?_
  rw [Nat.sub_mul]
  omega

/-- The same boundary data remain valid when the height is increased by
any multiple of the cycle length. -/
theorem pump_boundary (hb : 0 < b) (h : T.Flat k r H x)
    (hp : 0 < p) (cy : T.A.Walk p x x) (size : N*p+N*N*p ≤ H)
    (w : T.A.Walk d x y) (phase : d+j = H+t*p) : T.Boundary k r j y := by
  induction j generalizing d y with
  | zero => exact T.flat_boundary hb (T.local_flat h hp cy w phase (by omega))
  | succ j ih =>
    have hc (i : Nat) (hi : i < b) : T.Boundary k r j (T.child y i) :=
      ih (T.A.join w (T.child_walk y hi)) (by omega)
    apply (T.boundary_iff hb hc).mpr
    intro i hi
    obtain ⟨m,s,hm,he,el,er⟩ :=
      T.short_pair (T.child y i) (T.child y (i+1)) hp j
    have hl : T.Flat k r (m+1) y :=
      T.local_flat (t := t) h hp cy (T.A.join (T.A.repeat_cycle cy s) w)
        (by omega) (by omega)
    have hc' (a : Nat) (ha : a < b) : T.Boundary k r m (T.child y a) :=
      T.flat_boundary hb (T.flat_down hl (T.child_walk y ha) (by omega))
    unfold Fits
    rw [el,er]
    exact (T.boundary_iff hb hc').mp (T.flat_boundary hb hl) i hi

/-- One reachable failure at the cutoff gives a *fixed* reachable state
and an infinite arithmetic progression of suffix lengths with rank > 1. -/
theorem fails_forever (hb : 0 < b) (hx : T.A.Reachable x)
    (hn : 1 < rank (T.block (cutoff N M) x)) :
    ∃ y i p, T.A.Reachable y ∧ 0 < p ∧ p ≤ N ∧
      ∀ t, 1 < rank (T.block (i+t*p) y) := by
  let H := N*N + N*N*N
  have ht := rank_le (T.block (cutoff N M) x)
  obtain ⟨k,r,z,hz,hr,h⟩ :=
    T.flat_exists (M-1) (N+H) hx (Nat.le_refl (cutoff N M)) (by omega)
  obtain ⟨d,p,y,hp,hd,w,cy⟩ := T.A.cycle hb z
  let J := N+H-d
  have h₀ : T.Flat k r J y := T.flat_down h w (by unfold J; omega)
  have hs : N*p + N*N*p ≤ J := by
    have h₁ := Nat.mul_le_mul_left N (show p ≤ N by omega)
    have h₂ := Nat.mul_le_mul_left (N*N) (show p ≤ N by omega)
    unfold J H
    omega
  refine ⟨y,k+J,p,T.reachable_down hz w,hp,by omega,?_⟩
  intro t
  have w₀ : T.A.Walk 0 y y := rfl
  rw [Nat.add_assoc, (T.pump_boundary (t := t) (j := J+t*p) hb h₀ hp cy hs w₀
    (by omega)).1]
  omega

end Driver

end IMark.Driven
