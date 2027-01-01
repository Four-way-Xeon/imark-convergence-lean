import IMark.Research.PulseLine
import IMark.Research.Grid23

/-!
# Rigidity of eventual periods in the two sampled sequences

Suppose that the marked samples repeat with period p from threshold N.
Then the game is pointwise convergent exactly when this very period
works from sample number one. In the other case no sample at or after
the original threshold is marked. One explicit sample distinguishes
the two branches given the periodicity hypothesis.
-/

namespace IMark.Long.Pulse

open Rank GrowthSquare
open ScaleChange (Rare offset)

variable {u v p N d m n x : Nat}

private theorem locate (d i j x : Nat) :
    place (30*(d*x)) i j = 30*(d*place x i j) := by
  unfold place
  ac_rfl

theorem SeedLine.every (h : SeedLine u d) (hx : 0 < x) (K : Nat) :
    Everywhere (Seed u) (30*(d*x)) K := by
  intro i j _ _
  rw [locate]
  exact h _ (pos hx i j)

theorem SeedLine.pointwise (h : SeedLine u d) (hd : 0 < d) (g : Star u v) :
    Pointwise u v := by
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  apply Pulse.pointwise g
  apply mark_of_seeds hu
  intro K
  exact ⟨30*(d*1),by omega,h.every (by decide) K⟩

theorem SeedLine.copy_at (h : SeedLine u d) (hd : 0 < d) (g : u = 1 ∨ u = 2)
    (L M : Nat) : ∃ y, M ≤ y ∧ d ∣ y ∧ Copy u L (30*y) := by
  have all := h.every (Nat.succ_pos M) (L+2)
  have long : L < 2^L := Nat.lt_pow_self (by decide)
  have agree := (grow (K := L) g (Nat.mul_pos (by decide : 0 < 30) (Nat.mul_pos hd (Nat.succ_pos M))) all
    (i := L+1) (j := L+1) (by omega) (by omega) (by omega) (by omega)).shorter
      (by omega : L ≤ 4*2^L)
  rw [locate] at agree
  have factor : 0 < 2^(L+1)*3^(L+1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have le : M+1 ≤ place (M+1) (L+1) (L+1) := Nat.le_mul_of_pos_left _ factor
  exact ⟨_,Nat.le_trans (by omega : M ≤ place (M+1) (L+1) (L+1))
    (Nat.le_mul_of_pos_left _ hd),Nat.dvd_mul_right _ _,agree⟩

private theorem Copy.repeat {L : Nat} (e : Copy u L (30*x)) (hn : 1 ≤ n)
    (up : 30*n ≤ L) : Rare u n ↔ Rare u (x+n) := by
  have sample := e (30*n-offset u) (by unfold offset; omega) (by omega)
  rw [show 30*x+(30*n-offset u) = 30*(x+n)-offset u by unfold offset; omega] at sample
  unfold Rare ScaleChange.Bit
  split
  · exact sample.symm
  exact not_congr sample.symm

theorem Tail.pure_of_line (h : Tail u p N) (g : u = 1 ∨ u = 2) (hd : 0 < d)
    (line : SeedLine u d) : Pure u p := by
  intro n hn
  obtain ⟨x,hx,_,agree⟩ := line.copy_at hd g (30*(n+p)) N
  apply (agree.repeat hn (by omega)).trans
  rw [h.period _ (by omega),Nat.add_assoc]
  exact (agree.repeat (by omega) (Nat.le_refl _)).symm

private theorem DryLine.clear (h : DryLine u d) (k : Nat) :
    Grid.Clear u (5-u) (place (30*d) k k) k := by
  intro i j ij
  rw [divide _ (by omega) (by omega)]
  let q := 2^(k-i)*3^(k-j)
  have hq : 0 < q := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  change ¬ Z u (q*(30*d))
  rw [Nat.mul_comm, Nat.mul_assoc]
  exact h _ hq

private theorem DryLine.none (h : DryLine u d) (g : u = 1 ∨ u = 2)
    (hn : 2 ≤ n) : ∃ a, d ∣ a ∧ ¬ Rare u (n+a) := by
  let t := 30*n-offset u
  let k := t+7
  let y := place (30*d) k k
  have dvd : 6^k ∣ y := by
    unfold y place
    rw [← Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  have space : t < 2^t := Nat.lt_pow_self (by decide)
  have big : 34 ≤ t := by unfold t offset; omega
  have aligned : Grid.Aligned u (5-u) y (t+7) := ⟨dvd,h.clear k⟩
  let a := d*(2^k*3^k)
  have eq : 30*(n+a)-offset u = y+t := by
    have rep : y = 30*a := by unfold y a place; ac_rfl
    rw [rep]
    unfold t offset
    omega
  refine ⟨a,Nat.dvd_mul_right _ _,?_⟩
  unfold Rare ScaleChange.Bit
  rw [eq]
  rcases g with rfl|rfl
  · rw [ite_eq_left rfl]
    have act : Grid.Aligned 1 4 y (t+3) := aligned.restrict (by omega)
    intro z
    have bad := (act.forward14 (m := t) (by omega)).mp z
    unfold t offset at bad
    omega
  rw [ite_eq_right (by decide : ¬ 2 = 1)]
  intro miss
  apply miss
  exact (Grid.forward23 dvd aligned.clear (m := t) (by omega) big).mpr
    (by unfold t offset; omega)

theorem Tail.empty_of_dry (h : Tail u p N) (g : u = 1 ∨ u = 2)
    (hd : p ∣ d) (dry : DryLine u d) :
    ∀ n, N ≤ n → ¬ Rare u n := by
  intro n hn hit
  have late := (h.period (n+p) (by omega)).mp ((h.period n hn).mp hit)
  have := h.pos
  obtain ⟨a,da,out⟩ := dry.none g (n := n+p+p) (by omega)
  exact out ((h.repeat (by omega) (Nat.dvd_trans hd da)).mp late)

theorem Tail.no_pointwise_of_dry (h : Tail u p N) (g : Star u v)
    (hd : p ∣ d) (dry : DryLine u d) : ¬ Pointwise u v := by
  intro pw
  obtain ⟨x,hx,drop⟩ := (ScaleChange.pointwise_iff g).mp pw N
  exact h.empty_of_dry (by unfold Star at g; omega) hd dry x (by omega) drop.1

theorem Tail.criterion (h : Tail u p N) (g : Star u v) :
    Pointwise u v ↔ Rare u (p*(N+100)+(2-u)) := by
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  constructor
  · intro pw
    apply Classical.byContradiction
    intro no
    exact h.no_pointwise_of_dry g (stride_dvd p N) (fun _ hx => (h.line hu hx).2 no) pw
  intro b
  have active : SeedLine u (stride p N) := fun _ hx => (h.line hu hx).1 b
  exact active.pointwise (stride_pos h.pos _) g

theorem Tail.dichotomy (h : Tail u p N) (g : Star u v) :
    (Pointwise u v ∧ Pure u p ∧ SeedLine u (stride p N)) ∨
      (¬ Pointwise u v ∧ (∀ n, N ≤ n → ¬ Rare u n) ∧ DryLine u (stride p N)) := by
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  rcases h.alternative hu with line|dry
  · have pos := stride_pos h.pos N
    exact Or.inl ⟨line.pointwise pos g,h.pure_of_line hu pos line,line⟩
  exact Or.inr ⟨h.no_pointwise_of_dry g (stride_dvd _ _) dry,
    h.empty_of_dry hu (stride_dvd _ _) dry,dry⟩

private theorem initial (g : u = 1 ∨ u = 2) : Rare u 1 := by
  rcases g with rfl|rfl
  · exact (ScaleChange.first 0).mpr (by decide +kernel)
  have known := Sparse.base_sound (u := 2) (v := 3) (n := 64) (x := 0x0c606318c6230863)
    (by decide) (by decide) (by decide +kernel)
  apply (ScaleChange.second 0).mpr
  intro z
  exact (by decide +kernel : ¬ (0x0c606318c6230863 : Nat).testBit 23 = true)
    ((known 23 (by decide)).mpr z)

/-- The period is unchanged, and the periodic branch has no transient. -/
theorem Tail.pointwise_iff_pure (h : Tail u p N) (g : Star u v) :
    Pointwise u v ↔ Pure u p := by
  refine ⟨fun pw => ((h.dichotomy g).resolve_right (fun no => no.1 pw)).2.1,?_⟩
  intro pure
  have start : Tail u p 1 := ⟨h.pos,pure⟩
  have first := initial (show u = 1 ∨ u = 2 by unfold Star at g; omega)
  have recurring := (start.repeat (Nat.le_refl 1) (Nat.dvd_mul_right p N)).mp first
  have large : N ≤ p*N := Nat.le_mul_of_pos_left _ h.pos
  exact ((h.dichotomy g).resolve_right (fun no => no.2.1 _ (by omega) recurring)).1

end IMark.Long.Pulse
