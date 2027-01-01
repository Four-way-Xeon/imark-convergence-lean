import IMark.Research.RayStateCode
import IMark.Research.RayStateMachine

/-!
# A finite-prefix machine for the parity forecast

For d=bc and length cutoff (bd)^k, remember prefixes below 6d^k
literally. A larger prefix still inside the cutoff has j<k remaining
digits. Its continuation code lives in [24d^j, 48d^j) before the
common shift. These intervals are disjoint for distinct j.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthBits GrowthParity Complexity

variable {b d c x y j k t X z : Nat} {K : Nat → Nat → Nat}

def forecast (X n : Nat) := if n < X then symbol (odd n) else 0

def Band (b X x j : Nat) := b^j*x < X ∧ X ≤ b^(j+1)*x

private theorem band_exists (small : x < X) (high : X ≤ b^k*x) :
    ∃ j, j < k ∧ Band b X x j := by
  induction k with
  | zero => simp at high;omega
  | succ k ih =>
    by_cases earlier : X ≤ b^k*x
    · obtain ⟨j,lt,h⟩ := ih earlier
      exact ⟨j,by omega,h⟩
    exact ⟨k,by omega,by unfold Band;omega⟩

theorem Band.read (band : Band b ((b*d)^k) x j) (hb : 1 < b)
    (level : j < k) (r : Fin (b^t)) :
    b^t*x+r.val < (b*d)^k ↔ t ≤ j := by
  obtain ⟨a,c⟩ := band
  constructor
  · intro lt
    apply Nat.le_of_not_gt
    intro high
    have low : b^(j+1)*x ≤ b^t*x := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by omega : 0 < b) high)
    omega
  intro low
  have early := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by omega : 0 < b) low)
  have before : b^t*x < (b*d)^k := Nat.lt_of_le_of_lt early a
  have dv : b^t ∣ (b*d)^k := by
    rw [Nat.mul_pow]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  obtain ⟨m,eq⟩ := dv
  rw [eq] at before ⊢
  have lt := Nat.lt_of_mul_lt_mul_left before
  have next := Nat.mul_le_mul_left (b^t) lt
  rw [Nat.mul_succ] at next
  omega

private theorem lower (hb : 1 < b) (hd : b ≤ d) (level : j < k) :
    b^j ≤ d^k := Nat.le_trans (Nat.pow_le_pow_left hd j)
      (Nat.pow_le_pow_right (by omega) (by omega))

private theorem grow (hd : 1 < d) (lt : j < k) : 2*d^j ≤ d^k := by
  have le := Nat.pow_le_pow_right (by omega : 0 < d) lt
  rw [Nat.pow_succ'] at le
  exact Nat.le_trans (Nat.mul_le_mul_right _ hd) le

def Layer (b d k : Nat) (K : Nat → Nat → Nat) (x z : Nat) :=
  (x < 6*d^k ∧ z=x) ∨
  ((b*d)^k ≤ x ∧ z=6*d^k) ∨
  (6*d^k ≤ x ∧ ∃ j, j < k ∧ Band b ((b*d)^k) x j ∧
     z=6*d^k+1+24*d^j+K j x)

private theorem cover (hb : 1 < b) (hd : b ≤ d)
    (short : ∀ j n, K j n < 24*d^j) (x k : Nat) :
    ∃ z, z < 31*d^k ∧ Layer b d k K x z := by
  have pos : 0 < d^k := Nat.pow_pos (by omega)
  by_cases small : x < 6*d^k
  · exact ⟨x,by omega,.inl ⟨small,rfl⟩⟩
  by_cases last : (b*d)^k ≤ x
  · exact ⟨6*d^k,by omega,.inr (.inl ⟨last,rfl⟩)⟩
  have high : (b*d)^k ≤ b^k*x := by rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨j,level,band⟩ := band_exists (by omega) high
  have := grow (by omega : 1 < d) level
  have := short j x
  exact ⟨_,by omega,.inr (.inr ⟨by omega,j,level,band,rfl⟩)⟩

private theorem layer_eq (hb : 1 < b) (hd : b ≤ d)
    (short : ∀ j n, K j n < 24*d^j)
    (sound : ∀ j x y, 6*b^j ≤ x → 6*b^j ≤ y → K j x=K j y → Suffixes b j x y)
    (a : Layer b d k K x z) (e : Layer b d k K y z) :
    future b (forecast ((b*d)^k)) x=future b (forecast ((b*d)^k)) y := by
  rcases a with ⟨_,_⟩|⟨xl,_⟩|⟨xs,i,il,ib,ie⟩ <;>
    rcases e with ⟨_,_⟩|⟨yl,_⟩|⟨ys,j,jl,jb,je⟩
  · rw [show x=y by omega]
  · omega
  · omega
  · omega
  · funext t r
    have pos : 0 < b^t := Nat.pow_pos (by omega)
    have := Nat.le_mul_of_pos_left x pos
    have := Nat.le_mul_of_pos_left y pos
    unfold future forecast
    split <;> split <;> omega
  · omega
  · omega
  · omega
  have same : i=j := by
    have left := short i x
    have right := short j y
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have := grow (by omega : 1 < d) lt;omega
    · exact eq
    have := grow (by omega : 1 < d) gt;omega
  subst j
  have room := lower hb hd il
  have matchSuffix := sound i x y (by omega) (by omega) (by omega)
  funext t r
  unfold future forecast
  simp only [ib.read hb il r,jb.read hb jl r]
  split
  · next low => rw [matchSuffix t low _ r.isLt]
  rfl

theorem forecast_machine (h : Split b c) (hb : 1 < b) (k : Nat) :
    Nonempty (DigitMachine b (31*(b*c)^k) (forecast ((b^2*c)^k))) := by
  have hd := Nat.le_mul_of_pos_right b (h.positive hb)
  let K (j : Nat) := Classical.choose (codes h hb j)
  have short (j : Nat) := (Classical.choose_spec (codes h hb j)).1
  have sound (j : Nat) := (Classical.choose_spec (codes h hb j)).2
  have all (n : Nat) := cover (K := K) hb hd short n k
  let tag (n : Nat) := Classical.choose (all n)
  have ok (n : Nat) := Classical.choose_spec (all n)
  rw [Nat.pow_two,Nat.mul_assoc]
  apply realize tag (fun n => (ok n).1)
  intro x y same
  have a : Layer b (b*c) k K x (tag x) := (ok x).2
  rw [same] at a
  exact layer_eq hb hd short sound a (ok y).2

end IMark.Long.OffsetGrid.StateCost
