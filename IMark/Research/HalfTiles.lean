import IMark.Research.HalfTilesBridge

/-!
# Simultaneous low and high counts on an interval and its double

A chain of 104+48k tiles contains k complete aligned comparisons.
The doubled interval has exactly 432 zeros per 1440 heaps. Its half
has at least the stated quota in each of the k consecutive groups
of 720 heaps. The origins are linked by an exact factor of two.
-/

namespace IMark.Long.HalfTiles

open Tiles Density Floor

def Coupled (u v q : Nat) : Prop :=
  ∀ k : Nat, ∃ x, 144 ∣ x ∧ count u v (2*x) (1440*k) = 432*k ∧
    q*k ≤ count u v x (720*k) ∧ ∀ i, i < k → q ≤ count u v (x+720*i) 720

variable {u v a q k : Nat} {g : Plan}

private theorem collect (h : ∀ i, i < k → q ≤ count u v (a+720*i) 720) :
    q*k ≤ count u v a (720*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := h k (by omega)
    have hp := ih (fun i hi => h _ (by omega))
    unfold count at he hp ⊢
    rw [Nat.mul_succ 720,total_add,Nat.mul_succ]
    omega

set_option maxRecDepth 4096 in
/-- The 104 extra tiles cover both margins and all possible alignments.
The congruence 5·19 = −1 modulo 48 chooses a multiple of 288. -/
theorem project (hv : g.Valid) (hc : g.Checked) (ha : 6 ∣ a)
    (ht : ∀ i, i < 104+48*k → Piece g.u (value g.u g.v) (a+30*i)) :
    ∃ x, a ≤ 2*x ∧ 2*x+1440*k ≤ a+30*(104+48*k) ∧ 144 ∣ x ∧
      count g.u g.v (2*x) (1440*k) = 432*k ∧
      g.quota*k ≤ count g.u g.v x (720*k) ∧
      ∀ i, i < k → g.quota ≤ count g.u g.v (x+720*i) 720 := by
  let t := (19*(a/6))%48
  let B := a+30*t
  let x := B/2+720
  have h₁ : t < 48 := Nat.mod_lt _ (by decide)
  have hb : 288 ∣ B := by unfold B t;omega
  have he : 2*x = B+1440 := by unfold x;omega
  have ha' : 2*x = a+30*(t+48) := by unfold B at he;omega
  have local_count (i : Nat) (hi : i < k) : g.quota ≤ count g.u g.v (x+720*i) 720 := by
    have h : 288 ∣ B+1440*i := by omega
    rw [show x+720*i=(B+1440*i)/2+720 by unfold x;omega]
    apply Plan.local_lower hv hc h
    intro j hj
    rw [show B+1440*i+1260+30*j=a+30*(t+42+48*i+j) by unfold B;omega]
    exact ht _ (by omega)
  refine ⟨x,by omega,by omega,by omega,?_,collect local_count,local_count⟩
  have htop (i : Nat) (hi : i < 48*k) :
      Piece g.u (value g.u g.v) (2*x+30*i) := by
    rw [show 2*x+30*i=a+30*(t+48+i) by omega]
    exact ht _ (by omega)
  have := number hv.row htop
  rwa [show 1440*k=30*(48*k) by omega,show 432*k=9*(48*k) by omega]

theorem coupled (hv : g.Valid) (hc : g.Checked) (h : Tiles.Long g.u g.v) :
    Coupled g.u g.v g.quota := by
  intro k
  obtain ⟨a,ha,ht⟩ := h (104+48*k)
  obtain ⟨x,_,_,hx⟩ := project hv hc ha ht
  exact ⟨x,hx⟩

theorem Coupled.sharp (h : Coupled u v q) : Sharp u v := by
  intro K M _
  obtain ⟨x,_,hx,_⟩ := h M
  refine ⟨2*x,1440*M,by omega,?_⟩
  rw [hx]
  exact Nat.le_trans (by omega) (Nat.le_add_right _ _)

end IMark.Long.HalfTiles
