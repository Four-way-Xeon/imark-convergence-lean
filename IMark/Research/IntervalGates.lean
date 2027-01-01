import IMark.Research.IntervalBlocks

/-!
# Division inputs relative to a period

In either long block the divisor reads one phase ahead in the
preceding generation, except at an exceptional heap. This leaves
the prescribed score available. At a boundary the division supplies
precisely the missing low score.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d n m a b k i q x y : Nat}

def Before (R : Rules) (t d i : Nat) :=
  ∀ j, i=j+1 → Pattern R t d j

theorem input_iff (c : Clock R t d) :
    k ∈ R.inputs n ↔ ∃ q, 0<q ∧ n=d*q ∧ R.value q=k := by
  have hd := c.large
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,em,_,hn,divs,he⟩ := mem_divisions.mp hq
    rw [c.singleton,List.mem_singleton] at em
    subst e
    have eq : n=d*q := by rw [← he,Nat.mul_div_cancel' divs]
    refine ⟨q,?_,eq,rfl⟩
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at eq; omega
    omega
  · rintro ⟨q,hq,rfl,rfl⟩
    exact List.mem_map.mpr ⟨q,mem_divisions.mpr
      ⟨d,by rw [c.singleton];simp,Nat.lt_trans c.gt c.large,Nat.mul_pos (by omega) hq,
        Nat.dvd_mul_right _ _,Nat.mul_div_cancel_left _ (by omega)⟩,rfl⟩

theorem single (c : Clock R t d) (hq : 0 < q) :
    k ∈ R.inputs (d*q) ↔ R.value q=k := by
  rw [c.input_iff]
  constructor
  · rintro ⟨x,_,eq,h⟩
    rwa [Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.zero_lt_of_lt c.gt) c.large) eq]
  exact fun h => ⟨q,hq,rfl,h⟩

theorem follow_residue (hx : a ≤ x) (hy : b ≤ y)
    (eq : x%t=y%t) (step : a%t=(b+1)%t) :
    (y-b)%t=((x-a)%t+1)%t := by
  rw [Nat.mod_add_mod]
  apply cancel (k := a)
  calc
    _ = (y-b+(b+1))%t := by rw [Nat.add_mod,step,← Nat.add_mod]
    _ = (y+1)%t := by rw [show y-b+(b+1)=y+1 by omega]
    _ = (x+1)%t := by rw [Nat.add_mod,← eq,← Nat.add_mod]
    _ = _ := by rw [show x-a+1+a=x+1 by omega]

theorem next_ne (ht : 1 < t) (r : Nat) : (r+1)%t ≠ r%t := by
  exact Ne.symm (phase_ne (by omega) (by omega))

theorem left_input (c : Clock R t d) (p : Before R t d i)
    (l : start t d i ≤ n) (h : n < alpha d i) (m : k ∈ R.inputs n) :
    k=t ∨ k=((n-start t d i)%t+1)%t := by
  obtain ⟨q,pos,rfl,rfl⟩ := c.input_iff.mp m
  have hd := c.large
  cases i with
  | zero =>
    rw [alpha] at h
    have := Nat.le_mul_of_pos_right d pos
    omega
  | succ i =>
    have b := p i rfl
    have lo : start t d i ≤ q := by
      rw [start] at l
      cases i with
      | zero => rw [start];omega
      | succ i =>
        rw [start]
        rw [beta] at l
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans (by omega) l) (by omega)
    rw [alpha] at h
    have hi := Nat.lt_of_mul_lt_mul_left h
    by_cases eq : q=alpha d i
    · exact .inl (eq ▸ b.top)
    right
    rw [b.left q lo (by omega)]
    apply follow_residue l lo (c.mod_mul q)
    rw [start,Nat.add_mod,c.step_mod,← Nat.add_mod]

theorem left_safe (c : Clock R t d) (p : Before R t d i)
    (l : start t d i ≤ n) (h : n < alpha d i) :
    (n-start t d i)%t ∉ R.inputs n := by
  intro g
  have ht := c.size
  rcases c.left_input p l h g with v|v
  · have := Nat.mod_lt (n-start t d i) (by omega : 0<t)
    omega
  exact next_ne c.gt (n-start t d i) (by rw [Nat.mod_add_mod] at v;exact v.symm)

theorem previous_left (c : Clock R t d) (p : Before R t d i)
    (l : m < start t d i) (h : start t d i ≤ n) (gap : n<m+t) :
    R.value m ≠ (n-start t d i)%t := by
  cases i with
  | zero => rw [start] at l;omega
  | succ i =>
    have b := p i rfl
    rw [start] at l h ⊢
    rw [Nat.mod_eq_of_lt (by omega : n-(beta t d i+1)<t)]
    by_cases e : m=beta t d i
    · rw [e,b.bot];omega
    have z := c.right_tail (j := beta t d i-m) b.right (by omega) (by omega)
    rw [show beta t d i-(beta t d i-m)=m by omega] at z
    rw [z,ite_eq_right (by omega)]
    omega

theorem right_input (c : Clock R t d) (p : Pattern R t d i)
    (l : alpha d (i+1) < n) (h : n < beta t d (i+1)) (m : k ∈ R.inputs n) :
    k=t ∨ k=swap t (((n-alpha d (i+1))%t+1)%t) := by
  obtain ⟨q,pos,rfl,rfl⟩ := c.input_iff.mp m
  rw [alpha] at l
  rw [beta] at h
  have lo := Nat.lt_of_mul_lt_mul_left l
  have hi := Nat.lt_of_mul_lt_mul_left h
  by_cases e : q=beta t d i
  · left;rw [e,p.bot]
  right
  rw [p.right q (by omega) (by omega)]
  congr 1
  apply follow_residue (by rw [alpha];omega) (by omega) (c.mod_mul q)
  rw [alpha,c.mod_mul]

theorem right_safe (c : Clock R t d) (p : Before R t d i)
    (left : Left R t (start t d i) (alpha d i))
    (l : alpha d i<n) (h : n<beta t d i) :
    swap t ((n-alpha d i)%t) ∉ R.inputs n := by
  intro m
  have ht := c.size
  have hd := c.large
  cases i with
  | zero =>
    obtain ⟨q,pos,rfl,e⟩ := c.input_iff.mp m
    rw [alpha] at l e
    rw [beta] at h
    have hi := Nat.lt_of_mul_lt_mul_left h
    have lo : 1 < q := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rwa [Nat.mul_one]
    have r := left q (by rw [start];omega) (by rw [alpha];omega)
    rw [start,Nat.sub_zero,Nat.mod_eq_of_lt hi] at r
    have shift : d*q-d=d*(q-1) := by rw [Nat.mul_sub,Nat.mul_one]
    rw [r,shift,c.mod_mul,Nat.mod_eq_of_lt (by omega : q-1<t)] at e
    unfold swap at e
    repeat' first | omega | split at e
  | succ i =>
    have a := Nat.mod_lt (n-alpha d (i+1)) (by omega : 0<t)
    have b := Nat.mod_lt ((n-alpha d (i+1))%t+1) (by omega : 0<t)
    rcases c.right_input (p i rfl) l h m with z|z
    · have := swap_lt a;omega
    exact swap_ne a b (by rw [Nat.mod_add_mod];exact (next_ne c.gt _).symm) z

end IMark.Driven.IntervalSteps.Clock
