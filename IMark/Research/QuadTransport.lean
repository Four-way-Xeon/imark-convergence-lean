import IMark.Research.QuadModel
import IMark.Research.PeriodCopyShift

/-!
# Transporting four-copy rigidity along a long periodic segment

A block with period p ≡ ±6 (mod 36) supplies four copies, in
forward or reverse order. The finite test only compares the
central offsets 0 to 35 with the offsets 30 places later.
Moving each query to a full interior period covers both ends.
-/

namespace IMark.Long.Quad

open Matching Density

variable {u v a b p n m : Nat} {x : Nat → Nat}

def Certified (u v : Nat) := Board u v → False

/-- Four independent occurrences with prescribed residues.
The intervals may overlap. -/
theorem Certified.compare (cert : Certified u v) (g : Row u v)
    (large : ∀ s, s < 4 → 33264 ≤ x s)
    (align : ∀ s, s < 4 → x s % 36 = 6*s)
    (same : ∀ s, s < 4 → ∀ i, i ≤ 304 →
      (value u v (x 0+i-154) = 0 ↔ value u v (x s+i-154) = 0))
    (i : Nat) (hi : i < 36) :
    value u v (x 0+i) = 0 ↔ value u v (x 0+i+30) = 0 := by
  apply Classical.byContradiction
  intro no
  unfold Row at g
  exact cert ⟨x,by omega,by omega,by omega,large,align,same,i,hi,no⟩

theorem Certified.four (cert : Certified u v) (g : Row u v)
    (large : ∀ s, s < 4 → 33110 ≤ x s)
    (align : ∀ s, s < 4 → x s % 36 = (x 0+6*s)%36)
    (same : ∀ s, s < 4 → ∀ i, i ≤ n →
      (value u v (x 0+i) = 0 ↔ value u v (x s+i) = 0)) :
    Segment u v (x 0+189) (x 0+n-120) 30 := by
  intro m lo hi
  let t := m%36
  let y (s : Nat) := x s + (m - x 0 - t)
  have size : t < 36 := Nat.mod_lt _ (by decide)
  have big (s : Nat) (hs : s < 4) : 33264 ≤ y s := by
    have := large s hs
    unfold y
    omega
  have phase (s : Nat) (hs : s < 4) : y s%36 = 6*s := by
    have := align s hs
    unfold y t
    omega
  have eq (s : Nat) (hs : s < 4) (i : Nat) (small : i ≤ 304) :
      value u v (y 0+i-154) = 0 ↔ value u v (y s+i-154) = 0 := by
    have j := same s hs (m-x 0-t+i-154) (by omega)
    unfold y
    simpa only [show x 0+(m-x 0-t+i-154) = x 0+(m-x 0-t)+i-154 by omega,
      show x s+(m-x 0-t+i-154) = x s+(m-x 0-t)+i-154 by omega] using j
  have use := cert.compare g big phase eq t size
  rwa [show y 0+t = m by unfold y;omega] at use

private def index (p s : Nat) := if p%36 = 6 then s else 3-s
private def adjust (m p : Nat) := if p%36 = 6 then m%36 else (m+18)%36

private theorem idx (s : Nat) (hs : s < 4) : index p s ≤ 3 := by
  unfold index
  split <;> omega

private theorem selected (hp : p%36 = 6 ∨ p%36 = 30) (hm : 36 ≤ m)
    (s : Nat) (hs : s < 4) : (m-adjust m p + index p s * p)%36 = 6*s := by
  unfold adjust index
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl|rfl|rfl|rfl <;>
    split <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.reduceSub,Nat.reduceMul] <;> omega

private theorem inside (cert : Certified u v) (g : Row u v)
    (h : Segment u v a b p) (hp : p%36 = 6 ∨ p%36 = 30)
    (lo : a+189 ≤ m) (large : 33299 ≤ m) (hi : m+3*p+150 ≤ b) :
    value u v m = 0 ↔ value u v (m+30) = 0 := by
  let t := adjust m p
  have sz : t < 36 := by unfold t adjust;split <;> omega
  let y (s : Nat) := m-t+index p s*p
  have bound (s : Nat) (hs : s < 4) : index p s*p ≤ 3*p :=
    Nat.mul_le_mul_right p (idx s hs)
  have big (s : Nat) (_hs : s < 4) : 33264 ≤ y s := by unfold y; omega
  have eq (s : Nat) (hs : s < 4) (i : Nat) (small : i ≤ 304) :
      value u v (y 0+i-154) = 0 ↔ value u v (y s+i-154) = 0 := by
    have h₀ := bound 0 (by decide)
    have h₁ := bound s hs
    unfold y
    rw [show m-t+index p 0*p+i-154 = m-t+i-154+index p 0*p by omega,
      show m-t+index p s*p+i-154 = m-t+i-154+index p s*p by omega]
    exact PeriodCopy.agree h (by omega) (by omega) (by omega) (by omega)
  have same := cert.compare g big (selected hp (by omega)) eq t sz
  rw [show y 0+t = m+index p 0*p by unfold y;omega,
    show m+index p 0*p+30 = m+30+index p 0*p by omega] at same
  have bound₀ := bound 0 (by decide)
  exact (PeriodCopy.shift h (n := index p 0) (x := m) (by omega) (by omega)).trans
    (same.trans (PeriodCopy.shift h (n := index p 0) (x := m+30) (by omega) (by omega)).symm)

/-- Transfer a test at one interior period to the entire segment. -/
theorem from_interior {c d : Nat} (h : Segment u v a b p) (hp : 0 < p)
    (lo : a ≤ c) (hi : c+p-1+d ≤ b)
    (rule : ∀ x, c ≤ x → x < c+p →
      (value u v x = 0 ↔ value u v (x+d) = 0)) : Segment u v a b d := by
  intro m hl hr
  by_cases side : c ≤ m
  · let i := (m-c)/p
    let x := c+(m-c)%p
    have eq : m = x+i*p := by
      have := Nat.mod_add_div (m-c) p
      unfold x i
      rw [Nat.mul_comm ((m-c)/p)]
      omega
    have le : c ≤ x := by unfold x; omega
    have lt : x < c+p := Nat.add_lt_add_left (Nat.mod_lt (m-c) hp) _
    have f := PeriodCopy.shift h (n := i) (x := x) (by omega) (by omega)
    have g := PeriodCopy.shift h (n := i) (x := x+d) (by omega) (by omega)
    rw [← eq] at f
    rw [show x+d+i*p = m+d by omega] at g
    exact f.symm.trans ((rule _ le lt).trans g)
  let i := (c-1-m)/p+1
  have div := Nat.div_add_mod (c-1-m) p
  have rem := Nat.mod_lt (c-1-m) hp
  have eq : i*p = p*((c-1-m)/p)+p := by unfold i;rw [Nat.succ_mul,Nat.mul_comm _ p]
  have f := PeriodCopy.shift h (n := i) (x := m) hl (by omega)
  have g := PeriodCopy.shift h (n := i) (x := m+d) (by omega) (by omega)
  rw [show m+d+i*p = m+i*p+d by omega] at g
  exact f.trans ((rule _ (by omega) (by omega)).trans g.symm)

/-- There is no dependence on the location of the right endpoint. -/
theorem Certified.thirty (cert : Certified u v) (g : Row u v)
    (h : Segment u v a b p) (hp : p%36 = 6 ∨ p%36 = 30)
    (long : max a 33110 + 4*p+338 ≤ b) : Segment u v a b 30 := by
  refine from_interior (c := max a 33110+189) h (by omega) (by omega) (by omega) ?_
  intro x lo hi
  exact inside cert g h hp (by omega) (by omega) (by omega)

end IMark.Long.Quad
