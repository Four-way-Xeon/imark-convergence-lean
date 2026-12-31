import IMark.Research.Twin23Model
import IMark.Research.Twin23Book
import IMark.Research.Density

/-!
# Parity from a long zero word in the second game

Equal words at starting positions of opposite parity have a central
interval with the ordinary two-zero pattern. A uniform bound c would
therefore make the parity of every sufficiently late starting position
recoverable from c+279 consecutive zero indicators.
-/

namespace IMark.Long.Twin23

open Density Tracks

variable {a b x y L c : Nat}

/-- For opposite parities the central position of an equal pair
of words obeys the subtraction recurrence alone. -/
theorem central (hx : 9000 ≤ x) (hy : 9000 ≤ y) (ne : x%2 ≠ y%2)
    (same : ∀ i, i ≤ 243 → (P (x+i-123) ↔ P (y+i-123))) :
    P x ↔ ¬P (x-3) ∧ ¬P (x-2) := by
  constructor
  · exact fun h => ⟨sub_v_ne (by decide : 0 < 3) (by omega) h,
      sub_u_ne (by decide : 0 < 2) (by omega) h⟩
  rintro ⟨h₃,h₂⟩
  apply Classical.byContradiction
  intro no
  suffices w : Nonempty Pair by
    obtain ⟨w⟩ := w
    exact impossible w.satisfies
  by_cases even : x%2 = 0
  · exact ⟨⟨x,y,hx,hy,even,by omega,same,no,h₂,h₃⟩⟩
  have e : P x ↔ P y := by simpa using same 123 (by decide)
  have e₂ : P (x-2) ↔ P (y-2) := by
    simpa only [show x+121-123 = x-2 by omega,show y+121-123 = y-2 by omega]
      using same 121 (by decide)
  have e₃ : P (x-3) ↔ P (y-3) := by
    simpa only [show x+120-123 = x-3 by omega,show y+120-123 = y-3 by omega]
      using same 120 (by decide)
  exact ⟨⟨y,x,hy,hx,by omega,by omega,fun i hi => (same i hi).symm,
    mt e.mpr no,mt e₂.mpr h₂,mt e₃.mpr h₃⟩⟩

private theorem full (hx : 3 ≤ x)
    (step : ∀ z, x ≤ z → z ≤ x+4 → (P z ↔ ¬P (z-3) ∧ ¬P (z-2))) :
    window 2 3 x = 2 := by
  let f (z : Nat) := decide (value 2 3 z = 0)
  have run (z : Nat) (lo : x ≤ z) (hi : z ≤ x+4) :
      f z = !(f (z-3) || f (z-2)) := by
    apply Bool.eq_iff_iff.mpr
    simp [f]
    exact step z lo hi
  have tab : ∀ a b c : Bool,
      let d := !(a || b)
      let e := !(b || c)
      let f := !(c || d)
      let g := !(d || e)
      let h := !(e || f)
      d.toNat + (e.toNat + (f.toNat + (g.toNat + h.toNat))) = 2 := by decide +kernel
  have bit (i : Nat) : mark 2 3 i = (f i).toNat := by
    unfold mark f
    split <;> simp_all
  simp only [window,count,total,bit,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd]
  rw [run (x+4) (by omega) (by omega),
    show x+4-3 = x+1 by omega,show x+4-2 = x+2 by omega,
    run (x+3) (by omega) (by omega),
    show x+3-3 = x by omega,show x+3-2 = x+1 by omega,
    run (x+2) (by omega) (by omega),
    show x+2-3 = x-1 by omega,show x+2-2 = x by omega,
    run (x+1) (by omega) (by omega),
    show x+1-3 = x-2 by omega,show x+1-2 = x-1 by omega,
    run x (by omega) (by omega)]
  exact tab _ _ _

/-- This implication has no convergence hypothesis. The two words can
be arbitrarily far apart. Only the 123 left and 120 right boundary
positions are lost. -/
theorem opposite_pattern (ha : 9000 ≤ a) (hb : 9000 ≤ b) (ne : a%2 ≠ b%2)
    (same : ∀ i, i ≤ L+247 → (P (a+i) ↔ P (b+i))) :
    ∃ r, Pattern 2 3 (a+123) (a+123+L+4) r := by
  apply full_pattern (h := .inr ⟨rfl,rfl⟩) (by omega)
  intro x lo hi
  apply full (by omega)
  intro z zl zh
  let y := b+(z-a)
  apply central (y := y) (by omega) (by unfold y; omega) (by unfold y; omega)
  intro i hi'
  have eq := same (z+i-123-a) (by omega)
  rwa [show a+(z+i-123-a) = z+i-123 by omega,
    show b+(z+i-123-a) = y+i-123 by unfold y; omega] at eq

/-- Under uniform convergence equal late words of length c+279
can occur only at positions of the same parity. -/
theorem parity (hc : PaperBound 2 3 c) (ha : 9000 ≤ a) (hb : 9000 ≤ b)
    (same : ∀ i, i < c+279 → (value 2 3 (a+i) = 0 ↔ value 2 3 (b+i) = 0)) :
    a%2 = b%2 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨r,pattern⟩ := opposite_pattern (L := c+31) ha hb ne
    (fun i hi => same i (by omega))
  have := bound23 hc pattern
  omega

end IMark.Long.Twin23
