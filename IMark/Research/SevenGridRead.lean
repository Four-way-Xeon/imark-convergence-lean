import IMark.Research.PlusSeven14Grid
import IMark.Research.ConePhase

/-!
# A phase-preserving, one-offset test for projection weight

At a common heap y+7 record a win in the first game or a loss in the
second, according to the game being tested. A square of side k+5 in
which all readings pass forces a weight at least 2^(k+1)-1 at the
explicit heap 36*6^k*x. The multiplier preserves the phase modulo five.
-/

namespace IMark.Long.SevenGrid

open GrowthSquare Rank

variable {x i j k r u v : Nat}

/-- The two games ask for opposite outcomes at exactly the same offset. -/
def Reads (u v y : Nat) : Prop := value u v (y+7)=0 ↔ u=2

def top (x k : Nat) := place (36*x) k k

theorem top_eq (x k : Nat) : top x k = 6^k*(36*x) := by
  unfold top place
  rw [← Nat.mul_pow]

theorem top_mod (x k : Nat) : top x k % 5 = x%5 := by
  have e : 6^k % 5=1 := by
    induction k with
    | zero => decide
    | succ j h => rw [Nat.pow_succ,Nat.mul_mod,h]
  rw [top_eq,Nat.mul_mod,e,Nat.one_mul,Nat.mod_mod]
  omega

theorem top_dvd (x k : Nat) : 6^k ∣ top x k := ⟨36*x,top_eq _ _⟩

private theorem corner (g : Star u v) (hx : 0 < x)
    (h : Everywhere (Reads u v) x (k+5)) (a : i ≤ k) (b : j ≤ k) :
    value u v (place (36*x) i j) ≠ 0 := by
  let m := place x i j
  have pos : 0 < m := GrowthSquare.pos hx _ _
  have obs (s t : Nat) (hs : s ≤ 4) (ht : t ≤ 2) : Reads u v ((2^s*3^t)*m) := by
    rw [show 2^s*3^t*m=place x (i+s) (j+t) by
      unfold m place
      rw [Nat.pow_add,Nat.pow_add]
      ac_rfl]
    exact h _ _ (by omega) (by omega)
  rw [show place (36*x) i j=36*m by unfold m place; ac_rfl]
  intro z
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have read (s t : Nat) (hs : s ≤ 4) (ht : t ≤ 2) : ¬ Z (2^s*3^t*m+7) :=
      fun q => (by decide : ¬1=2) ((obs s t hs ht).mp q)
    rw [show 36*m=18*(2*m) by omega] at z
    rcases five (by omega) z with e|e|e|e|e
    · apply read 3 1 (by decide) (by decide)
      rwa [show 2^3*3^1*m=12*(2*m) by omega]
    · apply read 2 2 (by decide) (by decide)
      rwa [show 2^2*3^2*m=18*(2*m) by omega]
    · apply read 4 1 (by decide) (by decide)
      rwa [show 2^4*3^1*m=24*(2*m) by omega]
    · apply read 3 2 (by decide) (by decide)
      rwa [show 2^3*3^2*m=36*(2*m) by omega]
    · apply read 4 2 (by decide) (by decide)
      rwa [show 2^4*3^2*m=72*(2*m) by omega]
  · exact second (by omega) z ((obs 2 2 (by decide) (by decide)).mpr rfl)

theorem clear (g : Star u v) (hx : 0 < x) (h : Everywhere (Reads u v) x (k+5)) :
    Grid.Clear u v (top x k) k := by
  intro i j ij
  rw [top,divide _ (by omega) (by omega)]
  exact corner g hx h (by omega) (by omega)

theorem high (g : Star u v) (hx : 0 < x) (h : Everywhere (Reads u v) x (k+5)) :
    Grid.radius k < OffsetGrid.weight u v (top x k) :=
  (OffsetGrid.Clear.of_exact (top_dvd _ _) (clear g hx h)).lower

theorem depth (k : Nat) : k ≤ Grid.radius k := by
  induction k with
  | zero => simp [Grid.radius]
  | succ k ih => rw [Grid.radius]; omega

private theorem from_ordinary (g : Star u v) (h : Ordinary u v 7 x) : Reads u v x := by
  rw [Reads,h 7 (by decide)]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem phase_iff (g : Star u v) (r : Nat) :
    ConePhase.Heavy u v r ↔ ∀ N, ∃ x, 0 < x ∧ x%5=r ∧ Everywhere (Reads u v) x N := by
  constructor
  · intro q N
    obtain ⟨x,hx,m,h⟩ := q.square g N 7 0
    exact ⟨x,hx,m,fun _ _ l s => from_ordinary g (h _ _ (by omega) (by omega))⟩
  · intro p k
    obtain ⟨x,hx,m,h⟩ := p (k+5)
    exact ⟨top x k,(top_mod x k).trans m,Nat.lt_of_le_of_lt (depth k) (high g hx h)⟩

theorem unbounded_iff (g : Star u v) :
    OffsetGrid.Unbounded u v ↔ Thick (Reads u v) := by
  constructor
  · intro q N
    obtain ⟨x,hx,h⟩ := ordinary_square g q N 7 0
    exact ⟨x,hx,fun _ _ l s => from_ordinary g (h _ _ (by omega) (by omega))⟩
  · intro p k
    obtain ⟨x,hx,h⟩ := p (k+5)
    exact ⟨top x k,Nat.lt_of_le_of_lt (depth k) (high g hx h)⟩

end IMark.Long.SevenGrid
