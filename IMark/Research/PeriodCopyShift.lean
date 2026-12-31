import IMark.Research.PeriodCopyData
import IMark.Research.UnitPeriod

/-!
# From a repeated word to simultaneous residue constraints

For M = e*N, the e-spaced multiples of any p coprime to N visit every
residue modulo M compatible with the starting residue modulo e.
Each of these copies uses at most M-1 period shifts. The certificates
then force a zero among a position and its two subtraction options.
-/

namespace IMark.Long.PeriodCopy

open Matching Density

variable {u v p a b x r n N M e : Nat}

private theorem visit {q : Nat} (hp : Nat.Coprime p N) (hr : r < N) :
    ∃ i, i < N ∧ (q+i*p)%N = r := by
  let f := fun i => (q+i*p)%N
  have pos : 0 < N := by omega
  have uniq : ((List.range N).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.getElem_map,List.getElem_range]
    simp only [List.length_map,List.length_range] at hj
    intro same
    have lo := Nat.mod_add_div (q+i*p) N
    have hi' := Nat.mod_add_div (q+j*p) N
    have dv : N ∣ (j-i)*p := by
      refine ⟨(q+j*p)/N-(q+i*p)/N,?_⟩
      rw [Nat.mul_sub,Nat.mul_sub_right_distrib]
      have le := Nat.mul_le_mul_right p (Nat.le_of_lt ij)
      unfold f at same
      omega
    have dvd := hp.symm.dvd_of_dvd_mul_right dv
    have := Nat.le_of_dvd (by omega : 0 < j-i) dvd
    omega
  by_cases yes : r ∈ (List.range N).map f
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp yes
    exact ⟨i,List.mem_range.mp hi,eq⟩
  have add := List.nodup_cons.mpr ⟨yes,uniq⟩
  have sub : r :: (List.range N).map f ⊆ List.range N := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact List.mem_range.mpr hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact List.mem_range.mpr (Nat.mod_lt _ pos)
  have := add.length_le_of_subset sub
  simp at this
  omega

private theorem align (he : 0 < e) (hp : Nat.Coprime p N)
    (hr : r < e*N) (eq : r%e = x%e) :
    ∃ j k, j < e*N ∧ x+j*p = e*N*k+r := by
  have hr' : r/e < N := (Nat.div_lt_iff_lt_mul he).mpr (by rwa [Nat.mul_comm])
  obtain ⟨i,hi,rem⟩ := visit (q := x/e) hp hr'
  let k := (x/e+i*p)/N
  refine ⟨e*i,k,Nat.mul_lt_mul_of_pos_left hi he,?_⟩
  have h : r/e+N*k = x/e+i*p := by
    rw [← rem]
    exact Nat.mod_add_div _ _
  have h' := congrArg (e*·) h
  rw [Nat.mul_add,Nat.mul_add] at h'
  have hx := Nat.mod_add_div x e
  have hv := Nat.mod_add_div r e
  rw [Nat.mul_assoc e i, Nat.mul_assoc e N]
  omega

private theorem shift (h : Segment u v a b p) (hx : a ≤ x)
    (hi : x+n*p ≤ b) : value u v x = 0 ↔ value u v (x+n*p) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hi ⊢
    exact (ih (by omega)).trans (h _ (by omega) hi)

private theorem local_rule (h : Segment u v a b p) (hx : a ≤ x)
    (g : Row u v) (he : 0 < e) (hp : Nat.Coprime p N)
    (size : e*N ≤ 216) (hi : x+(e*N-1)*p+432 ≤ b)
    (cert : Certified ⟨u,v,e*N,e,x%e⟩) :
    ¬Miss ⟨u,v,e*N,e,x%e⟩ x := by
  have choose (r : Nat) : ∃ k, r < e*N → r%e = x%e → ∀ t, t ≤ 432 →
      (value u v (x+t) = 0 ↔ value u v (e*N*k+r+t) = 0) := by
    by_cases good : r < e*N ∧ r%e = x%e
    · obtain ⟨j,k,hj,eq⟩ := align he hp good.1 good.2
      refine ⟨k,?_⟩
      intro _ _ t ht
      have := Nat.mul_le_mul_right p (by omega : j ≤ e*N-1)
      rw [← eq, Nat.add_right_comm x (j*p)]
      exact shift h (by omega) (by omega)
    exact ⟨0,fun lo eq => (good ⟨lo,eq⟩).elim⟩
  obtain ⟨k,hk⟩ := Classical.skolem.mp choose
  have pos : 0 < u ∧ u < v := by unfold Row at g; omega
  exact cert.excludes pos.1 pos.2 size (k := k) hk

private theorem cert12 (x : Nat) : Certified ⟨1,4,36,9,x%9⟩ := by
  have cases : x%9 = 0 ∨ x%9 = 1 ∨ x%9 = 2 ∨ x%9 = 3 ∨ x%9 = 4 ∨ x%9 = 5 ∨ x%9 = 6 ∨ x%9 = 7 ∨ x%9 = 8 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h
  · rw [h]; exact checkedu1d2r0
  · rw [h]; exact checkedu1d2r1
  · rw [h]; exact checkedu1d2r2
  · rw [h]; exact checkedu1d2r3
  · rw [h]; exact checkedu1d2r4
  · rw [h]; exact checkedu1d2r5
  · rw [h]; exact checkedu1d2r6
  · rw [h]; exact checkedu1d2r7
  · rw [h]; exact checkedu1d2r8

private theorem cert22 (x : Nat) : Certified ⟨2,3,36,9,x%9⟩ := by
  have cases : x%9 = 0 ∨ x%9 = 1 ∨ x%9 = 2 ∨ x%9 = 3 ∨ x%9 = 4 ∨ x%9 = 5 ∨ x%9 = 6 ∨ x%9 = 7 ∨ x%9 = 8 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h
  · rw [h]; exact checkedu2d2r0
  · rw [h]; exact checkedu2d2r1
  · rw [h]; exact checkedu2d2r2
  · rw [h]; exact checkedu2d2r3
  · rw [h]; exact checkedu2d2r4
  · rw [h]; exact checkedu2d2r5
  · rw [h]; exact checkedu2d2r6
  · rw [h]; exact checkedu2d2r7
  · rw [h]; exact checkedu2d2r8

private theorem cert13 (x : Nat) : Certified ⟨1,4,36,4,x%4⟩ := by
  have cases : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases cases with h|h|h|h
  · rw [h]; exact checkedu1d3r0
  · rw [h]; exact checkedu1d3r1
  · rw [h]; exact checkedu1d3r2
  · rw [h]; exact checkedu1d3r3

private theorem cert23 (x : Nat) : Certified ⟨2,3,216,8,x%8⟩ := by
  have cases : x%8 = 0 ∨ x%8 = 1 ∨ x%8 = 2 ∨ x%8 = 3 ∨ x%8 = 4 ∨ x%8 = 5 ∨ x%8 = 6 ∨ x%8 = 7 := by omega
  rcases cases with h|h|h|h|h|h|h|h
  · rw [h]; exact checkedu2d3r0
  · rw [h]; exact checkedu2d3r1
  · rw [h]; exact checkedu2d3r2
  · rw [h]; exact checkedu2d3r3
  · rw [h]; exact checkedu2d3r4
  · rw [h]; exact checkedu2d3r5
  · rw [h]; exact checkedu2d3r6
  · rw [h]; exact checkedu2d3r7

private theorem rule (g : Row u v) (h : Segment u v a b p)
    (hp : ¬6 ∣ p) (hx : a ≤ x) (hi : x+215*p+432 ≤ b) :
    ∃ M e : Nat, ¬Miss ⟨u,v,M,e,x%e⟩ x := by
  by_cases even : 2 ∣ p
  · have cp : Nat.Coprime p 3 := by
      apply Nat.Coprime.symm
      unfold Nat.Coprime
      rw [Nat.gcd_rec]
      rcases (by omega : p%3 = 1 ∨ p%3 = 2) with e|e <;> rw [e] <;> decide
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,local_rule h hx (.inl ⟨rfl,rfl⟩) (by decide : 0 < 4)
        (cp.pow_right 2) (by decide) (by omega) (cert13 x)⟩
    · exact ⟨_,_,local_rule h hx (.inr ⟨rfl,rfl⟩) (by decide : 0 < 8)
        (cp.pow_right 3) (by decide) (by omega) (cert23 x)⟩
  have cp : Nat.Coprime p 2 := by
    apply Nat.Coprime.symm
    unfold Nat.Coprime
    rw [Nat.gcd_rec,show p%2 = 1 by omega]
    decide
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,_,local_rule h hx (.inl ⟨rfl,rfl⟩) (by decide : 0 < 9)
      (cp.pow_right 2) (by decide) (by omega) (cert12 x)⟩
  · exact ⟨_,_,local_rule h hx (.inr ⟨rfl,rfl⟩) (by decide : 0 < 9)
      (cp.pow_right 2) (by decide) (by omega) (cert22 x)⟩

/-- A shared word extending far enough through the shifted copies has
ordinary five-step propagation, even if the period is even or ternary. -/
theorem carry (g : Row u v) (h : Segment u v a b p)
    (hp : ¬6 ∣ p) (hx : a ≤ x) (hi : x+215*p+432 ≤ b)
    (hz : value u v (x+211) = 0) : value u v (x+216) = 0 := by
  obtain ⟨_,_,no⟩ := rule g h hp hx hi
  apply Classical.byContradiction
  intro miss
  apply no
  intro t ht
  change t = 216 ∨ t = 216-u ∨ t = 216-v at ht
  change value u v (x+t) ≠ 0
  unfold Row at g
  rcases ht with rfl | rfl | rfl
  · exact miss
  · rw [show x+(216-u) = x+211+v by omega]
    exact Tracks.add_v_ne (by omega) hz
  · rw [show x+(216-v) = x+211+u by omega]
    exact Tracks.add_u_ne (by omega) hz

private theorem agree {s i j : Nat} (h : Segment u v a b p)
    (li : a ≤ s+i*p) (hi : s+i*p ≤ b) (lj : a ≤ s+j*p) (hj : s+j*p ≤ b) :
    value u v (s+i*p) = 0 ↔ value u v (s+j*p) = 0 := by
  rcases Nat.le_total i j with ij | ji
  · have eq : s+j*p = s+i*p+(j-i)*p := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le ij]
    rw [eq] at hj ⊢
    exact shift h li hj
  · have eq : s+i*p = s+j*p+(i-j)*p := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le ji]
    rw [eq] at hi ⊢
    exact (shift h lj hi).symm

/-- Move the comparison into the first interior period. The reverse
implication follows by walking round the cycle in steps of five. -/
theorem five (g : Row u v) (h : Segment u v a b p)
    (hp : ¬6 ∣ p) (long : a+217*p+432 ≤ b) : Segment u v a b 5 := by
  have pos : 0 < p := by omega
  let k := (a+211)/p+1
  have lo : a+211 ≤ k*p := by
    have eq := Nat.mod_add_div (a+211) p
    have rem := Nat.mod_lt (a+211) pos
    unfold k
    rw [Nat.succ_mul, Nat.mul_comm ((a+211)/p)]
    omega
  have hi : k*p ≤ a+211+p := by
    unfold k
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have right (m : Nat) (hm : a ≤ m) (hb : m+5 ≤ b) :
      value u v m = 0 → value u v (m+5) = 0 := by
    let y := m%p+k*p
    have rem := Nat.mod_lt m pos
    have eq : m = m%p+m/p*p := by
      rw [Nat.mul_comm (m/p)]
      exact (Nat.mod_add_div m p).symm
    have e (z : Nat) (hz : z ≤ 5) : value u v (m+z) = 0 ↔ value u v (y+z) = 0 := by
      have a₁ : m+z = m%p+z+(m/p)*p := by omega
      have a₂ : y+z = m%p+z+k*p := by unfold y; omega
      rw [a₁,a₂]
      exact agree h (by omega) (by omega) (by omega) (by omega)
    intro zero
    have start : value u v y = 0 := (e 0 (by decide)).mp zero
    apply (e 5 (by decide)).mpr
    have step := carry g h hp (x := y-211) (by unfold y; omega) (by unfold y; omega)
    rw [show y-211+211 = y by unfold y; omega,
      show y-211+216 = y+5 by unfold y; omega] at step
    exact step start
  have back (y : Nat) (hy : a ≤ y) (endpt : y+5*p ≤ b)
      (z : value u v (y+5) = 0) : value u v y = 0 := by
    have go (i : Nat) (il : 0 < i) (iu : i ≤ p) : value u v (y+5*i) = 0 := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases first : i = 0
        · simpa [first] using z
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact right _ (by omega) (by omega) (ih (by omega) (by omega))
    exact (shift h hy endpt).mpr (go p pos (Nat.le_refl _))
  intro m hm hb
  refine ⟨right m hm hb,?_⟩
  intro z
  by_cases enough : m+5*p ≤ b
  · exact back m hm enough z
  let y := m-5*p
  have eq : y+5*p = m := by unfold y; omega
  have start : value u v (y+5) = 0 :=
    (shift h (n := 5) (by omega : a ≤ y+5) (by omega)).mpr
      (by rwa [show y+5+5*p = m+5 by omega])
  have prior := back y (by omega) (by omega) start
  have endp := (shift h (n := 5) (by omega : a ≤ y) (by omega)).mp prior
  rwa [eq] at endp

private theorem coprime_of_mod (h : p%6 = 1 ∨ p%6 = 5) : Nat.Coprime p 6 := by
  apply Nat.Coprime.symm
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  rcases h with e|e <;> rw [e] <;> decide

private theorem adjust (hp : ¬6 ∣ p) :
    ∃ i, i ≤ 3 ∧ Nat.Coprime (p+i*5) 6 := by
  by_cases odd : 2 ∣ p
  · exact ⟨3,by decide,coprime_of_mod (by omega)⟩
  by_cases ternary : 3 ∣ p
  · exact ⟨2,by decide,coprime_of_mod (by omega)⟩
  exact ⟨0,by decide,coprime_of_mod (by omega)⟩

/-- Add a small multiple of five to the period to obtain a unit
modulo six. Both the divisibility conclusion and the phase follow
from the short unit-period theorem. -/
theorem rigid (g : Row u v) (h : Segment u v a b p)
    (hp : ¬6 ∣ p) (long : a+217*p+432 ≤ b) :
    5 ∣ p ∧ ∃ r, ∀ x, a ≤ x → x ≤ b → (value u v x = 0 ↔ Tracks.flank u x r) := by
  have h5 := five g h hp long
  obtain ⟨i,hi,unit⟩ := adjust hp
  have combo : Segment u v a b (p+i*5) := by
    intro m hl hr
    rw [← Nat.add_assoc] at hr ⊢
    exact (h m hl (by omega)).trans (shift h5 (n := i) (x := m+p) (by omega) hr)
  have hv : v ≤ 4 := by unfold Row at g; omega
  obtain ⟨dvd,pattern⟩ := combo.unit_rigid g unit (by omega)
  exact ⟨by omega,pattern⟩

/-- Every long local repetition with period not divisible by six
therefore obstructs uniform synchronization. -/
theorem bound (g : Row u v) (h : Segment u v a b p)
    (hp : ¬6 ∣ p) {c : Nat} (hc : PaperBound u v c) :
    b < a + max (217*p+432) (c+9*v+8) := by
  by_cases long : a+217*p+432 ≤ b
  · have h5 := five g h hp long
    have := h5.unit_short g (by decide) hc
    unfold Row at g
    omega
  omega

private theorem count {W : Nat} (hw : 0 < W)
    (miss : ∀ a, ¬Segment u v a (a+W-1+p) p) (A N : Nat) :
    N/W ≤ total (defect u v p) A N := by
  let f := defect u v p
  have one (a : Nat) : 1 ≤ total f a W := by
    apply Nat.le_of_not_gt
    intro small
    apply miss a
    intro m lo hi
    have cut := total_add f a (m-a) (a+W-1-m+1)
    rw [show m-a+(a+W-1-m+1) = W by omega, Nat.add_sub_of_le lo, total] at cut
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

/-- Unconditional for shifts not divisible by either five or six. -/
theorem defects (g : Row u v) (hp : ¬6 ∣ p) (h5 : ¬5 ∣ p) (A N : Nat) :
    N/(216*p+433) ≤ total (defect u v p) A N := by
  apply count (by omega)
  intro a h
  exact h5 (rigid g h hp (by omega)).1

/-- A uniform bound would give a positive frequency of shift defects
for every shift outside the multiples of six. -/
theorem defects_of_bound (g : Row u v) (hp : ¬6 ∣ p)
    {c : Nat} (hc : PaperBound u v c) (A N : Nat) :
    N/max (216*p+433) (c+9*v+9-p) ≤ total (defect u v p) A N := by
  apply count (by omega)
  intro a h
  have := bound g h hp hc
  omega

end IMark.Long.PeriodCopy
