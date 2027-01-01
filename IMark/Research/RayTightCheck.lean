import IMark.Research.RayTightStep

/-!
# Finite verification of a ledger

Each score has a cap on the current power of two and two nondecreasing
bounds. A zero cap marks an unused score. By monotonicity, each scale
only needs to be tested against the highest permitted next score.
-/

namespace IMark.Long.Front.Config

/-- Byte-sized caps and two arrays of forty-bit natural numbers,
least significant entry first. -/
structure PackedLedger where
  caps : Nat
  sizes : Nat
  fees : Nat

namespace PackedLedger

def cap (p : PackedLedger) (r : Nat) := (p.caps >>> (8*r)) % 256
def size (p : PackedLedger) (r : Nat) := (p.sizes >>> (40*r)) % (2^40)
def fee (p : PackedLedger) (r : Nat) := (p.fees >>> (40*r)) % (2^40)

private theorem monotone (f : Nat → Nat) (hf : ∀ t : Fin 72, f t ≤ f (t.val+1))
    {i j : Nat} (h : i ≤ j) (hj : j ≤ 72) : f i ≤ f j := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases hi : i = j+1
    · rw [hi]
      exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (hf ⟨j,by omega⟩)

/-- A small set of finite inequalities suffices for all the numerical
obligations of a ledger, for any valid heap and any next state. -/
def certify (p : PackedLedger) (g : Config)
    (enabled : ∀ i : Fin 8, ∀ r : Fin 30, g.score i r ≤ 72 →
      2^i.val ≤ p.cap (g.score i r))
    (guard : ∀ r : Fin 73, p.cap r * 54000 ≤ p.size r)
    (incSize : ∀ r : Fin 72, p.size r ≤ p.size (r.val+1))
    (incFee : ∀ r : Fin 72, p.fee r ≤ p.fee (r.val+1))
    (scale : ∀ r : Fin 73, ∀ w : Fin 7, 0 < p.cap r → 25 ≤ r.val+8*w.val →
      let s := min 72 (r.val+8*w.val-25)
      27*p.size s+2000000 ≤ 3^w.val*p.size r ∧
      27*p.fee s+2000000+3^w.val*(p.cap r*540) ≤ 3^w.val*p.fee r) : Ledger g where
  floor := p.size
  error := p.fee
  guard i r hi hr hg := by
    have hc := enabled ⟨i,by omega⟩ ⟨r,hr⟩ hg
    exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (guard ⟨g.score i r,by omega⟩)
  pay i r s w hi hr hg hs hw h := by
    have hc : 2^i ≤ p.cap (g.score i r) := enabled ⟨i,by omega⟩ ⟨r,hr⟩ hg
    have hp := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hc
    have hsc := scale ⟨g.score i r,by omega⟩ ⟨w,by omega⟩ hp (by dsimp; omega)
    dsimp only at hsc
    have hle : s ≤ min 72 (g.score i r+8*w-25) := by omega
    have hmax : min 72 (g.score i r+8*w-25) ≤ 72 := by omega
    have hs₁ := monotone p.size incSize hle hmax
    have hs₂ := monotone p.fee incFee hle hmax
    have hc' := Nat.mul_le_mul_left (3^w) (Nat.mul_le_mul_right 540 hc)
    constructor <;> omega

end PackedLedger
end IMark.Long.Front.Config
