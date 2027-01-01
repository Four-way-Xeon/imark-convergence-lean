import IMark.Research.Edge14Band
import IMark.Research.Edge23Band

/-!
# Joint restrictions at a common boundary of the starred games

Let Q be the new weight plus one and W the weight five places
earlier, with the game indicated by a subscript. If both relative
drops are steep then Q₂₃ divides 2Q₁₄. There is only one possibility
with Q₂₃ > Q₁₄. In this case, after dividing by Q₁₄, the weights
in the two games alternate in opposite phases down exact thirds.

At a common losing centre, both weights instead have the same
phase. These implications place no assumption on how often such
simultaneous events occur.
-/

namespace IMark.Long.EdgeJoint

open OffsetGrid Multiples

variable {n m x a b c d i j k r : Nat}

private theorem exponent (h : Edge14.Steep n) (s : Edge23.Steep n)
    (e : Edge14.Entry n a b m) (f : Edge23.Entry n c d x) : c ≤ a ∧ d ≤ 1 := by
  have cap := (e.location (k := 0) (by simpa [Edge14.Steep] using h)).2
  have dvd := f.location (k := 0) (by simpa [Edge23.Steep] using s)
  refine ⟨Nat.le_of_not_gt fun lt => cap ?_,f.shallow s⟩
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : a+3 ≤ c+2))
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) dvd)

/-- The second price always divides twice the first one. -/
theorem divides (h : Edge14.Steep n) (s : Edge23.Steep n) :
    Edge23.Q n ∣ 2*Edge14.Q n := by
  obtain ⟨a,b,m,e⟩ := h.entry
  obtain ⟨c,d,x,f⟩ := s.entry
  obtain ⟨le,small⟩ := exponent h s e f
  unfold Edge23.Q
  rw [f.dyadic s]
  have dvd := Nat.mul_dvd_mul_left 2 e.dyadic.1
  rw [← Nat.pow_succ'] at dvd
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : c+d ≤ a+1)) dvd

private theorem parity (p : Edge23.Pair n) (h : 147*3^k ≤ 2*Edge23.W n+1)
    (off : ¬8 ∣ n) (init : Edge23.Z n ↔ r%2=0) (le : j ≤ k+1) :
    Edge23.Z (n/3^j) ↔ (j+r)%2=0 := by
  induction j with
  | zero => simpa using init
  | succ j ih =>
    have old := ih (by omega)
    rw [p.alternate h off (show j ≤ k by omega)] at old
    by_cases e : (j+r)%2=0
    · exact iff_of_false (old.mpr e) (by omega)
    exact iff_of_true (Classical.byContradiction fun no => e (old.mp no)) (by omega)

private theorem read (p : Edge23.Pair n) (h : 147*3^k ≤ 2*Edge23.W n+1)
    (off : ¬8 ∣ n) (init : Edge23.Z n ↔ r%2=0) (le : j ≤ k) :
    weight 2 3 (n/3^j) = (j+r)%2 := by
  have here := parity p h off init (show j ≤ k+1 by omega)
  by_cases even : (j+r)%2=0
  · have no : ¬0 < weight 2 3 (n/3^j) := fun pos => weight_pos.mp pos (here.mpr even)
    omega
  have pos := weight_pos.mpr (fun hit => even (here.mp hit))
  have hit := (parity p h off init (show j+1 ≤ k+1 by omega)).mpr (by omega)
  have dvd := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show j+1 ≤ k+1 by omega)) (p.tower h).1
  obtain ⟨x,eq⟩ := dvd
  have div : 3 ∣ n/3^j := by
    rw [eq,Nat.pow_succ,Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    exact Nat.dvd_mul_right _ _
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at hit
  have up := entry_bound hit 0 1
  rw [Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_div_cancel' div] at up
  omega

/-- The common losing case. After j exact thirds, the two weights
are equal to the parity of j. -/
theorem together (z : Edge14.Z n) (y : Edge23.Z n)
    (h : 125*3^k < Edge14.W n+2) (s : 147*3^k ≤ 2*Edge23.W n+1) :
    n%24=12 ∧ 3^(k+1) ∣ n ∧
    ∀ j, j ≤ k → weight 1 4 (n/3^j) = j%2 ∧ weight 2 3 (n/3^j) = j%2 := by
  obtain ⟨off,dv,_⟩ := Edge14.tower z h
  have hi : 36 ≤ Edge23.W n := Nat.le_trans (by decide) (Edge23.enough s)
  have mul := Edge23.multiple hi y
  have p := ((Edge23.centre hi).mp y).1
  exact ⟨by omega,dv,fun j le => ⟨Edge14.binary z h le,read p s off
    (r := 0) (iff_of_true y rfl) le⟩⟩

/-- If game two pays more, both games have the same dyadic
prefix. Game two uses one more third and pays exactly twice as much. -/
theorem alignment (h : Edge14.Steep n) (s : Edge23.Steep n)
    (lt : Edge14.Q n < Edge23.Q n)
    (e : Edge14.Entry n a b m) (f : Edge23.Entry n c d x) :
    c=a ∧ b=0 ∧ d=1 ∧ m=3*x ∧ Edge14.Q n=2^a ∧ Edge23.Q n=2*Edge14.Q n := by
  obtain ⟨le,small⟩ := exponent h s e f
  have pay : Edge23.Q n = 2^(c+d) := f.dyadic s
  have low : 2^a ≤ Edge14.Q n := Nat.le_of_dvd (Nat.succ_pos _) e.dyadic.1
  have gt : a < c+d := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  have ca : c=a := by omega
  have dd : d=1 := by omega
  subst c d
  rw [Nat.pow_succ] at pay
  have bb : b=0 := by
    have p := e.price
    by_cases hi : 1 ≤ b
    · have big := Nat.mul_le_mul_left (2^a)
        (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 3) hi) 1)
      rw [Nat.pow_one] at big
      omega
    omega
  subst b
  have eq := e.atPoint.symm.trans f.atPoint
  rw [Nat.pow_zero,Nat.one_mul,Nat.pow_one] at eq
  have price := e.price
  rw [Nat.pow_zero] at price
  exact ⟨rfl,rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq,
    by omega,by omega⟩

/-- The weights at the quotient m = n/Q₁₄ alternate in opposite
phases. The same m works on the entire interval of exact thirds. -/
theorem opposite (h : 250*3^k*Edge14.Q n < Edge14.W n+2)
    (s : 74*3^k*Edge23.Q n < Edge23.W n+2) (lt : Edge14.Q n < Edge23.Q n) :
    Edge23.Q n=2*Edge14.Q n ∧
    ∃ m, n=Edge14.Q n*m ∧ m%24=12 ∧ 3^(k+1) ∣ m ∧
    ∀ j, j ≤ k → weight 1 4 (m/3^j) = j%2 ∧ weight 2 3 (m/3^j) = (j+1)%2 := by
  have pos := Nat.pow_pos (n := k) (by decide : 0 < 3)
  have h' : Edge14.Steep n := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)) h
  have s' : Edge23.Steep n := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)) s
  obtain ⟨a,b,m,e⟩ := h'.entry
  obtain ⟨c,d,x,f⟩ := s'.entry
  obtain ⟨ca,rfl,rfl,eq,pay,twice⟩ := alignment h' s' lt e f
  subst c
  have orig := e.atPoint
  rw [Nat.pow_zero,Nat.one_mul] at orig
  obtain ⟨off,dv,_⟩ := e.tower h
  have p : Edge23.Pair m := by
    rw [eq]
    simpa using (f.at_top s').1
  have even := p.even
  have three : 3 ∣ m := ⟨x,eq⟩
  have hit : ¬Edge23.Z m := by
    intro z
    have low := entry_bound z a 0
    rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one,← orig] at low
    unfold Edge23.Q at twice
    have := Nat.pow_pos (n := a) (by decide : 0 < 2)
    omega
  have upper := Edge23.smooth_le m a 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul,← orig] at upper
  have high : 148*3^k < Edge23.W m+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
    rw [twice,pay] at s
    rw [show 2^a*(148*3^k)=74*3^k*(2*2^a) by
      rw [show (148 : Nat)=2*74 by decide];ac_rfl]
    exact Nat.lt_of_lt_of_le s upper
  refine ⟨twice,m,by rwa [pay],by omega,dv,fun j le => ⟨e.binary h le,?_⟩⟩
  exact read p (k := k) (by omega) off (r := 1) (iff_of_false hit (by decide)) le

end IMark.Long.EdgeJoint
