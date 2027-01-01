import IMark.Research.FifthStairModel

/-!
# Four markers on the second fifth staircase

The four markers have a common origin and spacing twice the unit R.
The next origin is obtained by advancing d+2 units. A logarithmic
bound on the number of levels suffices for every input, including
the base-six case and the short initial plateau.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

abbrev A (d h : Nat) := stone d 3 1 h
abbrev B (d h : Nat) := stone d 3 3 h
abbrev C (d h : Nat) := stone d 3 5 h
abbrev D (d h : Nat) := stone d 3 7 h
def R (d h : Nat) := d^(h+2)

theorem R_zero (d : Nat) : R d 0=d*d := by simp [R,Nat.pow_succ]
theorem R_succ (d h : Nat) : R d (h+1)=d*R d h := Nat.pow_succ'

theorem spacing (d h j : Nat) : stone d 3 (1+j) h=A d h+j*R d h := by
  induction h with
  | zero =>
    unfold A
    rw [stone_zero,stone_zero,R_zero]
    grind
  | succ h ih =>
    rw [stone_succ,ih,R_succ,show A d (h+1)=d*(A d h+3) from rfl]
    grind

theorem B_eq (d h : Nat) : B d h=A d h+2*R d h := spacing d h 2
theorem C_eq (d h : Nat) : C d h=A d h+4*R d h := spacing d h 4
theorem D_eq (d h : Nat) : D d h=A d h+6*R d h := spacing d h 6

theorem A_next (d h : Nat) : A d (h+1)=A d h+(d+2)*R d h := by
  induction h with
  | zero =>
    unfold A
    rw [stone_succ,stone_zero,R_zero]
    grind
  | succ h ih =>
    rw [show A d (h+1+1)=d*(A d (h+1)+3) from rfl,ih,R_succ]
    have step : d*(A d h+3)=A d h+(d+2)*R d h := ih
    grind

theorem B_next (d h : Nat) : B d (h+1)=A d h+(3*d+2)*R d h := by
  rw [B_eq,A_next,R_succ]
  grind

theorem align (d h : Nat) : d*(A d h+3)=A d h+(d+2)*R d h := A_next d h

theorem growing (hd : 6 ≤ d) (h : Nat) : 8*d+2+2^h ≤ A d h := by
  induction h with
  | zero =>
    have le := Nat.mul_le_mul_left d hd
    change 8*d+2+2^0 ≤ d*(d*1+3)
    rw [Nat.pow_zero,Nat.mul_one,Nat.mul_add]
    omega
  | succ h ih =>
    have le := Nat.mul_le_mul_right (A d h+3) (by omega : 2 ≤ d)
    rw [show A d (h+1)=d*(A d h+3) from rfl,Nat.pow_succ]
    omega

theorem large_R (hd : 6 ≤ d) (h : Nat) : 6*d ≤ R d h := by
  have le : d^2 ≤ d^(h+2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ,Nat.pow_one] at le
  exact Nat.le_trans (Nat.mul_le_mul_right d hd) le

theorem gaps (hd : 6 ≤ d) (h : Nat) :
    8*d+3+h ≤ A d h ∧ A d h+3*d < B d h ∧ B d h < C d h ∧
    C d h+3*d < D d h ∧ D d h < A d (h+1) := by
  have x := growing hd h
  have y := Nat.lt_pow_self (n:=h) (by decide : 1 < 2)
  have z := large_R hd h
  have large := Nat.mul_le_mul_right (R d h) (by omega : 8 ≤ d+2)
  rw [B_eq,C_eq,D_eq,A_next]
  omega

theorem A_mono {i j : Nat} (d : Nat) (le : i ≤ j) : A d i ≤ A d j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction m with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [← Nat.add_assoc,A_next]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

def InLevel (d a h : Nat) :=
  A d h < a+8*d+3 ∧ a+8*d+3 ≤ A d (h+1)

theorem InLevel.unique {i j : Nat} (x : InLevel d a i) (y : InLevel d a j) : i=j := by
  unfold InLevel at *
  by_cases l : i < j
  · have := A_mono d (show i+1 ≤ j from l)
    omega
  by_cases r : j < i
  · have := A_mono d (show j+1 ≤ i from r)
    omega
  omega

/-- Scan successive levels, stopping as soon as the right boundary
has been reached. The zero-fuel value is selected only on the last
possible level when called by level. -/
def scan (d a : Nat) : Nat → Nat → Nat
  | 0,h => h
  | k+1,h => if a+8*d+3 ≤ A d (h+1) then h else scan d a k (h+1)

def level (d a : Nat) := scan d a (a+1).log2 0

private theorem scan_spec (k h : Nat) (lo : A d h < a+8*d+3)
    (hi : a+8*d+3 ≤ A d (h+k+1)) : InLevel d a (scan d a k h) := by
  induction k generalizing h with
  | zero => exact ⟨lo,hi⟩
  | succ k ih =>
    rw [scan]
    split
    · exact ⟨lo,by assumption⟩
    apply ih (h+1) (by omega)
    rwa [show h+1+k+1=h+(k+1)+1 by omega]

theorem level_spec (hd : 6 ≤ d) (lo : A d 0 < a+8*d+3) :
    InLevel d a (level d a) := by
  apply scan_spec _ _ lo
  rw [Nat.zero_add]
  have := growing hd ((a+1).log2+1)
  have := Nat.lt_log2_self (n:=a+1)
  omega

/-- The absolute start of permanent agreement. -/
def deadline (d a : Nat) : Nat :=
  if a+8*d+3 ≤ A d 0 then B d 0+1 else
    let h := level d a
    if a+11*d+3 ≤ B d h then C d h+1
    else if a+8*d+3 ≤ C d h then D d h+1
    else if a+11*d+3 ≤ D d h then A d (h+1)+1
    else B d (h+1)+1

/-- Number of updates under the convention of the paper. -/
def lookup (d a : Nat) := deadline d a-a

theorem deadline_correct (hd : 6 ≤ d) (form : Formula23 d F) (a : Nat) :
    a+F a=deadline d a := by
  unfold deadline
  split
  · exact form.1 a (by assumption)
  have ⟨lo,hi⟩ := level_spec hd (a:=a) (by omega)
  obtain ⟨ab,bc,cd,da⟩ := form.2 (level d a)
  dsimp only
  split
  · exact ab a lo (by assumption)
  split
  · exact bc a (Nat.lt_of_not_ge (by assumption)) (by assumption)
  split
  · exact cd a (Nat.lt_of_not_ge (by assumption)) (by assumption)
  exact da a (Nat.lt_of_not_ge (by assumption)) hi

theorem lookup_correct (hd : 6 ≤ d) (form : Formula23 d F) (a : Nat) :
    lookup d a=F a := by
  rw [lookup,← deadline_correct hd form,Nat.add_sub_cancel_left]

/-- Exhaustive disjoint cases, with the first short plateau separate. -/
theorem schedule (hd : 6 ≤ d) (form : Formula23 d F) (a : Nat) :
    (a+8*d+3 ≤ A d 0 ∧ a+F a=B d 0+1) ∨ ∃ h,
      (A d h < a+8*d+3 ∧ a+11*d+3 ≤ B d h ∧ a+F a=C d h+1) ∨
      (B d h < a+11*d+3 ∧ a+8*d+3 ≤ C d h ∧ a+F a=D d h+1) ∨
      (C d h < a+8*d+3 ∧ a+11*d+3 ≤ D d h ∧ a+F a=A d (h+1)+1) ∨
      (D d h < a+11*d+3 ∧ a+8*d+3 ≤ A d (h+1) ∧ a+F a=B d (h+1)+1) := by
  by_cases first : a+8*d+3 ≤ A d 0
  · exact .inl ⟨first,form.1 a first⟩
  let h := level d a
  obtain ⟨lo,hi⟩ : InLevel d a h := level_spec hd (Nat.lt_of_not_ge first)
  obtain ⟨ab,bc,cd,da⟩ := form.2 h
  refine .inr ⟨h,?_⟩
  by_cases x : a+11*d+3 ≤ B d h
  · exact .inl ⟨lo,x,ab a lo x⟩
  by_cases y : a+8*d+3 ≤ C d h
  · exact .inr (.inl ⟨Nat.lt_of_not_ge x,y,bc a (Nat.lt_of_not_ge x) y⟩)
  by_cases z : a+11*d+3 ≤ D d h
  · exact .inr (.inr (.inl ⟨Nat.lt_of_not_ge y,z,cd a (Nat.lt_of_not_ge y) z⟩))
  exact .inr (.inr (.inr ⟨Nat.lt_of_not_ge z,hi,da a (Nat.lt_of_not_ge z) hi⟩))

private theorem choose (hd : 6 ≤ d) (inside : InLevel d a h) :
    deadline d a =
      if a+11*d+3 ≤ B d h then C d h+1
      else if a+8*d+3 ≤ C d h then D d h+1
      else if a+11*d+3 ≤ D d h then A d (h+1)+1
      else B d (h+1)+1 := by
  have lo := Nat.lt_of_le_of_lt (A_mono d (Nat.zero_le h)) inside.1
  rw [deadline,ite_eq_right (Nat.not_le_of_gt lo)]
  simp only [(level_spec hd lo).unique inside]

theorem lookup_formula (hd : 6 ≤ d) : Formula23 d (lookup d) := by
  constructor
  · intro a lo
    change a+8*d+3 ≤ A d 0 at lo
    change a+lookup d a=B d 0+1
    have := (gaps hd 0).2.1
    rw [lookup,deadline,ite_eq_left lo]
    omega
  intro h
  obtain ⟨_,b,c,dg,e⟩ := gaps hd h
  have bn := (gaps hd (h+1)).2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro a lo hi
    change A d h < a+8*d+3 at lo
    change a+11*d+3 ≤ B d h at hi
    change a+lookup d a=C d h+1
    rw [lookup,choose hd (show InLevel d a h from ⟨lo,by omega⟩),ite_eq_left hi]
    omega
  · intro a lo hi
    change B d h < a+11*d+3 at lo
    change a+8*d+3 ≤ C d h at hi
    change a+lookup d a=D d h+1
    rw [lookup,choose hd (show InLevel d a h from ⟨by omega,by omega⟩),
      ite_eq_right (Nat.not_le_of_gt lo),ite_eq_left hi]
    omega
  · intro a lo hi
    change C d h < a+8*d+3 at lo
    change a+11*d+3 ≤ D d h at hi
    change a+lookup d a=A d (h+1)+1
    rw [lookup,choose hd (show InLevel d a h from ⟨by omega,by omega⟩),
      ite_eq_right (by omega : ¬ a+11*d+3 ≤ B d h),ite_eq_right (Nat.not_le_of_gt lo),
      ite_eq_left hi]
    omega
  · intro a lo hi
    change D d h < a+11*d+3 at lo
    change a+8*d+3 ≤ A d (h+1) at hi
    change a+lookup d a=B d (h+1)+1
    rw [lookup,choose hd (show InLevel d a h from ⟨by omega,hi⟩),
      ite_eq_right (by omega : ¬ a+11*d+3 ≤ B d h),
      ite_eq_right (by omega : ¬ a+8*d+3 ≤ C d h),ite_eq_right (Nat.not_le_of_gt lo)]
    omega

theorem formula_iff (hd : 6 ≤ d) : Formula23 d F ↔ F=lookup d := by
  constructor
  · exact fun form => funext fun a => (lookup_correct hd form a).symm
  · rintro rfl
    exact lookup_formula hd

end IMark.Driven.Fifth.Stair.Second
