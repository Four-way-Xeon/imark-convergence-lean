import IMark.Research.Density
import IMark.Research.Matching

/-!
# Local repetitions of period coprime to six

Among four positions separated by a step prime to six, some position
allows neither division. If the zero word repeats, the subtraction
recurrence at that position transfers to its whole residue class
inside the segment. The argument works arbitrarily far from the origin.
-/

namespace IMark.Long.Matching

open Density Tracks

variable {u v p a b x c r : Nat}

private def Clean (u v x : Nat) : Prop :=
  value u v x = 0 ↔ value u v (x-v) ≠ 0 ∧ value u v (x-u) ≠ 0

private theorem unit_residue (hp : Nat.Coprime p 6) : p%6 = 1 ∨ p%6 = 5 := by
  have h := hp.symm
  unfold Nat.Coprime at h
  rw [Nat.gcd_rec] at h
  rcases (by omega : p%6 = 0 ∨ p%6 = 1 ∨ p%6 = 2 ∨ p%6 = 3 ∨ p%6 = 4 ∨ p%6 = 5)
    with e|e|e|e|e|e <;> rw [e] at h <;> first | omega | contradiction

private theorem transfer (g : Row u v) (h : Segment u v a b p)
    (hx : a+v ≤ x) (hb : x+p ≤ b) : Clean u v x ↔ Clean u v (x+p) := by
  unfold Row at g
  unfold Clean
  rw [show x+p-v = x-v+p by omega,show x+p-u = x-u+p by omega]
  have hp := h x (by omega) hb
  have hv := h (x-v) (by omega) (by omega)
  have hu := h (x-u) (by omega) (by omega)
  grind

private theorem clean (g : Row u v) (h : Segment u v a b p)
    (hp : Nat.Coprime p 6) (long : a+v+4*p ≤ b)
    (hx : a+v ≤ x) (hb : x ≤ b) : Clean u v x := by
  have residue := unit_residue hp
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hor : a+v+p ≤ x
    · have step := transfer g h (x := x-p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ x)] at step
      exact step.mp (ih (x-p) (by omega) (by omega) (by omega))
    have bad (n) (hn : a+v ≤ n) (hf : ¬ Clean u v n) : 2 ∣ n ∨ 3 ∣ n := by
      apply Classical.byContradiction
      intro no
      have free : 0 ∉ divValues u v n := fun e => no (gate_dvd e)
      apply hf
      unfold Clean
      unfold Row at g
      rw [real_zero_iff (by omega) (by omega) (by omega)]
      simp [free]
    apply Classical.byContradiction
    intro no
    have no₁ := mt (transfer g h hx (by omega)).mpr no
    have no₂ := mt (transfer g h (x := x+p) (by omega) (by omega)).mpr no₁
    have no₃ := mt (transfer g h (x := x+p+p) (by omega) (by omega)).mpr no₂
    have h₀ := bad x hx no
    have h₁ := bad _ (by omega) no₁
    have h₂ := bad _ (by omega) no₂
    have h₃ := bad _ (by omega) no₃
    omega

private def bit (u v x : Nat) := decide (value u v x = 0)

private theorem rule (h : Clean u v x) :
    bit u v x = !(bit u v (x-v) || bit u v (x-u)) := by
  apply Bool.eq_iff_iff.mpr
  simp [bit]
  exact h

private theorem bits (u v x : Nat) :
    window u v x = (bit u v x).toNat + ((bit u v (x+1)).toNat +
      ((bit u v (x+2)).toNat + ((bit u v (x+3)).toNat + (bit u v (x+4)).toNat))) := by
  have e (i : Nat) : mark u v i = (bit u v i).toNat := by
    unfold mark bit
    split <;> simp_all
  simp [window,count,total,e,Nat.add_assoc]

private theorem full14 (hx : 4 ≤ x) (f : ∀ y, x ≤ y → y ≤ x+4 → Clean 1 4 y) :
    window 1 4 x = 2 := by
  have tab : ∀ a b c d : Bool, ¬ (b = true ∧ c = true) →
      let e := !(a || d)
      let f := !(b || e)
      let g := !(c || f)
      let h := !(d || g)
      let i := !(e || h)
      e.toNat + (f.toNat + (g.toNat + (h.toNat + i.toNat))) = 2 := by decide +kernel
  have pair : ¬ (bit 1 4 (x-3) = true ∧ bit 1 4 (x-2) = true) := by
    simp only [bit,decide_eq_true_eq]
    rintro ⟨l,r⟩
    exact add_u_ne (by decide) l (by rwa [show x-3+1 = x-2 by omega])
  rw [bits,rule (f (x+4) (by omega) (by omega)),
    show x+4-4 = x by omega, show x+4-1 = x+3 by omega,
    rule (f (x+3) (by omega) (by omega)),
    show x+3-4 = x-1 by omega, show x+3-1 = x+2 by omega,
    rule (f (x+2) (by omega) (by omega)),
    show x+2-4 = x-2 by omega, show x+2-1 = x+1 by omega,
    rule (f (x+1) (by omega) (by omega)),
    show x+1-4 = x-3 by omega, show x+1-1 = x by omega,
    rule (f x (by omega) (by omega))]
  exact tab _ _ _ _ pair

private theorem full23 (hx : 3 ≤ x) (f : ∀ y, x ≤ y → y ≤ x+4 → Clean 2 3 y) :
    window 2 3 x = 2 := by
  have tab : ∀ a b c : Bool,
      let d := !(a || b)
      let e := !(b || c)
      let f := !(c || d)
      let g := !(d || e)
      let h := !(e || f)
      d.toNat + (e.toNat + (f.toNat + (g.toNat + h.toNat))) = 2 := by decide +kernel
  rw [bits,rule (f (x+4) (by omega) (by omega)),
    show x+4-3 = x+1 by omega, show x+4-2 = x+2 by omega,
    rule (f (x+3) (by omega) (by omega)),
    show x+3-3 = x by omega, show x+3-2 = x+1 by omega,
    rule (f (x+2) (by omega) (by omega)),
    show x+2-3 = x-1 by omega, show x+2-2 = x by omega,
    rule (f (x+1) (by omega) (by omega)),
    show x+1-3 = x-2 by omega, show x+1-2 = x-1 by omega,
    rule (f x (by omega) (by omega))]
  exact tab _ _ _

private theorem only_flank (g : Row u v)
    (hu : ¬flank u (x+u) r) (hv : ¬flank u (x+v) r) : flank u x r := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold flank at * <;> omega

private theorem period_mod {y : Nat} (g : Row u v) (hx : x%5 = (r+u)%5)
    (hy : (y+u)%5 = r%5) (fx : flank u (x+p) r) (fy : flank u (y+p) r) :
    5 ∣ p := by
  have edge : u = 1 ∨ u = 2 := by unfold Row at g; omega
  clear g
  rcases edge with rfl | rfl <;> unfold flank at fx fy <;>
    rcases fx with fx | fx <;> rcases fy with fy | fy <;> omega

private theorem exact_pattern (g : Row u v) (h : Pattern u v a b r)
    (hw : a+2*v ≤ b) (lx : a ≤ x) (rx : x ≤ b) :
    value u v x = 0 ↔ flank u x r := by
  refine ⟨?_,h x lx rx⟩
  intro p
  unfold Row at g
  by_cases hi : x+v ≤ b
  · have hu : ¬flank u (x+u) r := fun e =>
      add_u_ne (by omega) p (h _ (by omega) (by omega) e)
    have hv : ¬flank u (x+v) r := fun e =>
      add_v_ne (by omega) p (h _ (by omega) (by omega) e)
    exact only_flank g hu hv
  have hu : ¬flank u (x-u) r := fun e =>
    sub_u_ne (by omega) (by omega) p (h _ (by omega) (by omega) e)
  have hv : ¬flank u (x-v) r := fun e =>
    sub_v_ne (by omega) (by omega) p (h _ (by omega) (by omega) e)
  have eq : u+v = 5 := by omega
  apply only_flank g
  · unfold flank at hv ⊢
    rw [show x+u=x-v+5 by omega,Nat.add_right_comm (x-v) 5 u]
    simpa only [Nat.add_mod_right] using hv
  · unfold flank at hu ⊢
    rw [show x+v=x-u+5 by omega,Nat.add_right_comm (x-u) 5 u]
    simpa only [Nat.add_mod_right] using hu

private theorem representative (a s : Nat) :
    ∃ x, a ≤ x ∧ x ≤ a+4 ∧ x%5 = s%5 :=
  ⟨a+(s%5+5-a%5)%5,by omega,by omega,by omega⟩

private theorem shift_flank (u m r : Nat) (hp : 5 ∣ p) :
    flank u (m+p) r ↔ flank u m r := by
  have eq (z : Nat) : (z+p)%5 = z%5 := by
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hp, Nat.add_zero, Nat.mod_mod]
  unfold flank
  rw [Nat.add_right_comm m p,eq,eq]

/-- The length threshold is independent of the starting heap. The
phase need not be centred at zero. -/
theorem Segment.unit_rigid (h : Segment u v a b p) (g : Row u v)
    (hp : Nat.Coprime p 6) (long : a+4*p+v+4 ≤ b) :
    5 ∣ p ∧ ∃ r, ∀ x, a ≤ x → x ≤ b → (value u v x = 0 ↔ flank u x r) := by
  have bounds : 0 < u ∧ u < v ∧ v ≤ 4 := by unfold Row at g; omega
  have positive := unit_residue hp
  have full (x) (hx : a+v ≤ x) (hi : x ≤ b-4) : window u v x = 2 := by
    have good (y : Nat) (hy : x ≤ y) (hy' : y ≤ x+4) : Clean u v y :=
      clean g h hp (by omega) (by omega) (by omega)
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact full14 (by omega) good
    · exact full23 (by omega) good
  obtain ⟨r,pat⟩ := full_pattern g (by omega : a+v ≤ b-4) full
  rw [Nat.sub_add_cancel (by omega : 4 ≤ b)] at pat
  have core (x) (lo : a+v ≤ x) (hi : x ≤ b) : value u v x = 0 ↔ flank u x r :=
    exact_pattern g pat (by omega) lo hi
  obtain ⟨x,hxl,hxr,hx⟩ := representative (a+v) (r+u)
  obtain ⟨y,hyl,hyr,hy⟩ := representative (a+v) (r+5-u)
  have ry : (y+u)%5 = r%5 := by
    rw [Nat.add_mod y u,hy,← Nat.add_mod,Nat.sub_add_cancel (by omega),
      Nat.add_mod_right]
  have fx := (core (x+p) (by omega) (by omega)).mp
    ((h x (by omega) (by omega)).mp (pat x (by omega) (by omega) (.inr hx)))
  have fy := (core (y+p) (by omega) (by omega)).mp
    ((h y (by omega) (by omega)).mp (pat y (by omega) (by omega) (.inl ry)))
  have hp5 : 5 ∣ p := period_mod g hx ry fx fy
  clear fx fy
  refine ⟨hp5,r,?_⟩
  intro m hm hi
  by_cases he : a+v ≤ m
  · exact core _ he hi
  rw [h m hm (by omega),core (m+p) (by omega) (by omega)]
  exact shift_flank u m r hp5

/-- The bound on a local repetition is independent of its origin.
For v = 4 and 3, the second term is respectively c+44 and c+35. -/
theorem Segment.unit_short (h : Segment u v a b p) (g : Row u v)
    (hp : Nat.Coprime p 6) (hc : PaperBound u v c) :
    b < a + max (4*p+v+4) (c+9*v+8) := by
  by_cases long : a+4*p+v+4 ≤ b
  · obtain ⟨_,r,exact⟩ := h.unit_rigid g hp long
    have pat : Pattern u v a b r := fun m lo hi => (exact m lo hi).mpr
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have := bound14 hc pat
      omega
    · have := bound23 hc pat
      omega
  omega

/-- A shift defect compares zero indicators, without distinguishing
different positive Grundy values. -/
def defect (u v p n : Nat) : Nat :=
  if value u v n = 0 ↔ value u v (n+p) = 0 then 0 else 1

private theorem defect_count {W : Nat} (hw : 0 < W)
    (avoid : ∀ a, ¬Segment u v a (a+W-1+p) p) (A N : Nat) :
    N/W ≤ total (defect u v p) A N := by
  let f := defect u v p
  have one (a : Nat) : 1 ≤ total f a W := by
    apply Nat.le_of_not_gt
    intro small
    apply avoid a
    intro m lo hi
    have cut := total_add f a (m-a) (1+(a+W-1-m))
    rw [show m-a+(1+(a+W-1-m)) = W by omega, Nat.add_sub_of_le lo,
      Nat.add_comm 1 (a+W-1-m),total] at cut
    have zero : f m = 0 := by omega
    unfold f defect at zero
    split at zero
    · assumption
    · contradiction
  have many (k : Nat) : k ≤ total f A (W*k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Nat.mul_succ,total_add]
      exact Nat.add_le_add ih (one _)
  have h := total_add f A (W*(N/W)) (N%W)
  rw [Nat.div_add_mod] at h
  exact Nat.le_trans (many (N/W)) (by rw [h]; omega)

/-- No convergence assumption is needed when the period is also
not divisible by five. -/
theorem unit_defects (g : Row u v) (hp : Nat.Coprime p 6) (h5 : ¬5 ∣ p)
    (A N : Nat) : N/(3*p+v+5) ≤ total (defect u v p) A N := by
  apply defect_count (by omega)
  intro a h
  exact h5 (h.unit_rigid g hp (by omega)).1

/-- Under a uniform bound every shift prime to six has a positive
defect frequency, uniformly over the starting position. -/
theorem unit_defects_of_bound (g : Row u v) (hp : Nat.Coprime p 6)
    (hc : PaperBound u v c) (A N : Nat) :
    N/(max (3*p+v+5) (c+9*v+9-p)) ≤ total (defect u v p) A N := by
  apply defect_count (by omega)
  intro a h
  have := h.unit_short g hp hc
  omega

end IMark.Long.Matching
