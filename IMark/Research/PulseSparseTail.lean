import IMark.Research.PulseSparse

/-!
# A one-bit decision on every arithmetic progression of multiples

The hypothesis concerns the derived observation Probe(D*n) alone.
Neither the full outcomes nor the original sampled bits are assumed
periodic. If a period p is known on a tail, testing its first
multiple past the threshold distinguishes a uniform bound from
unbounded projection weights.
-/

namespace IMark.Long.Pulse

open Rank GrowthSquare
open SmoothDrop (Seen)
open ScaleChange (offset)
open OffsetGrid (Unbounded)

structure SparseTail (u D p N : Nat) : Prop where
  step : 0 < D
  pos : 0 < p
  period : ∀ n, N ≤ n → (Probe u (D*n) ↔ Probe u (D*(n+p)))

variable {u v b D p N n m x y : Nat}

theorem SparseTail.shift (h : SparseTail u D p N) (late : N ≤ n) (j : Nat) :
    Probe u (D*n) ↔ Probe u (D*(n+p*j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (h.period _ (by omega))

theorem SparseTail.multiple (h : SparseTail u D p N) (lo : N ≤ n)
    (div : p ∣ n) (hm : 0 < m) : Probe u (D*n) ↔ Probe u (D*n*m) := by
  obtain ⟨j,rfl⟩ := div
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.mul_assoc D (p*j),Nat.mul_succ, Nat.add_comm (p*j*k),Nat.mul_assoc p j]
  exact h.shift lo _

theorem SparseTail.on (h : SparseTail u D p N) (lo : N ≤ n)
    (div : p ∣ n) (hit : Probe u (D*n)) : On u (D*n) :=
  fun _ hm => (h.multiple lo div hm).mp hit

theorem SparseTail.off (h : SparseTail u D p N) (lo : N ≤ n)
    (div : p ∣ n) (miss : ¬ Probe u (D*n)) : Off u (D*n) :=
  fun _ hm yes => miss ((h.multiple lo div hm).mpr yes)

theorem SparseTail.test (h : SparseTail u D p N) (g : Star u v)
    (lo : N ≤ n) (hn : 0 < n) (div : p ∣ n) :
    ((∃ c, PaperBound u v c) ↔ Probe u (D*n)) ∧
    (Unbounded u v ↔ ¬ Probe u (D*n)) := by
  have big := Nat.mul_pos h.step hn
  constructor
  · constructor
    · exact fun b => Classical.byContradiction fun no =>
        (h.off lo div no).no_uniform g big b
    exact fun yes => (h.on lo div yes).uniform g big
  exact ⟨fun high yes => (GrowthWeight.unbounded_consequences g high).1
    ((h.on lo div yes).uniform g big),fun no => (h.off lo div no).high g big⟩

theorem SparseTail.first (h : SparseTail u D p N) (g : Star u v) :
    ((∃ c, PaperBound u v c) ↔ Probe u (D*firstAfter p N)) ∧
    (Unbounded u v ↔ ¬ Probe u (D*firstAfter p N)) := by
  obtain ⟨lo,_,div⟩ := firstAfter_bounds h.pos N
  exact h.test g (by omega) (by omega) div

theorem SparseTail.decision (h : SparseTail u D p N) (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ¬ Unbounded u v := by
  rw [(h.first g).1,(h.first g).2,Classical.not_not]

theorem no_sparse_period (g : Star u v) (no : ¬ ∃ c, PaperBound u v c)
    (low : ¬ Unbounded u v) : ∀ D p N, ¬ SparseTail u D p N :=
  fun _ _ _ h => no ((h.decision g).mpr low)

/-- Simultaneous positive-prefix copies at every multiple of a step. -/
theorem SeedLine.recurrent (h : SeedLine u b) (g : Star u v) (hb : 0 < b) (L : Nat) :
    ∃ T, 0 < T ∧ ∀ m, Copy u L (T*m) := by
  let T := 2^(L+1)*3^(L+1)*(30*b)
  have posT : 0 < T := Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (by omega)
  refine ⟨T,posT,?_⟩
  intro m
  by_cases e : m = 0
  · intro t _ _
    simp [e]
  have hm : 0 < m := by omega
  have base := Nat.mul_pos (by decide : 0 < 30) (Nat.mul_pos hb hm)
  have pow : L < 2^L := Nat.lt_pow_self (by decide)
  have same := grow (K := L) (by unfold Star at g; omega) base (h.every hm (L+2))
    (i := L+1) (j := L+1) (by omega) (by omega) (by omega) (by omega)
  rw [show T*m = place (30*(b*m)) (L+1) (L+1) by unfold T place; ac_rfl]
  exact same.shorter (by omega)

private theorem move_probe {L T : Nat} (hu : 0 < u) (copy : ∀ m, Copy u L (T*m))
    (start : 3 ≤ x) (room : 12*x+90 ≤ L) (a : Nat) :
    Probe u x ↔ Probe u (x+T*a) := by
  have same (y c : Nat) (lo : 3 ≤ y) (hi : y ≤ 2*x+15) :
      Seen u y ↔ Seen u (y+T*c) := by
    have good := copy (6*c) (6*y-offset u) (by unfold offset; omega) (by omega)
    rw [show T*(6*c)+(6*y-offset u) = 6*(y+T*c)-offset u by
      rw [show T*(6*c) = 6*(T*c) by ac_rfl]
      unfold offset
      omega] at good
    unfold Seen
    split
    · exact good.symm
    exact not_congr good.symm
  unfold Probe
  rw [show x+T*a+SmoothDrop.step u = x+SmoothDrop.step u+T*a by omega,
      show 2*(x+T*a) = 2*x+T*(2*a) by rw [Nat.mul_add,Nat.mul_left_comm 2 T]]
  rw [same x a start (by omega),same (x+SmoothDrop.step u) a (by omega)
    (by unfold SmoothDrop.step; omega),same (2*x) (2*a) (by omega) (by omega)]

theorem SparseTail.remove_cutoff (h : SparseTail u D p N) (g : Star u v)
    (bound : ∃ c, PaperBound u v c) (large : 3 ≤ D*n) :
    Probe u (D*n) ↔ Probe u (D*(n+p)) := by
  obtain ⟨lo,_,div⟩ := firstAfter_bounds h.pos N
  have on := h.on (Nat.le_of_lt lo) div ((h.first g).1.mp bound)
  obtain ⟨b,hb,line⟩ := on.line g (Nat.mul_pos h.step (by omega))
  obtain ⟨T,hT,copy⟩ := line.recurrent g hb (12*(D*(n+p))+90)
  have lim : D*n ≤ D*(n+p) := by rw [Nat.mul_add]; omega
  have e (m : Nat) : D*m+T*(D*N) = D*(m+T*N) := by
    rw [Nat.mul_add,Nat.mul_left_comm T D]
  have a := move_probe g.pos.1 copy large (by omega) (D*N)
  have b' := move_probe g.pos.1 copy (x := D*(n+p)) (by omega) (by omega) (D*N)
  have late : N ≤ T*N := Nat.le_mul_of_pos_left _ hT
  rw [e] at a b'
  exact a.trans ((h.period _ (by omega)).trans
    (by rw [show n+T*N+p = n+p+T*N by omega]; exact b'.symm))

end IMark.Long.Pulse
