import IMark.Research.RayLetterTrade

/-!
# Charging late arithmetic errors directly to missing losing flanks

At a centre 5m the two losing subtraction followers would force
the parity formula provided the formula holds at each exact quotient.
On an index divisible by at most one of the two primes, tracing back
a discrepancy follows a *single* prime. Each missing flank can be
responsible for at most two such tested positions in (X/2,X).
-/

namespace IMark.Long.OffsetGrid.StateCost

open Rank GrowthBits GrowthCost Density GrowthParity

variable {u v m n A X p q : Nat}

def Regular (u v m : Nat) := value u v (5*m-u)=0 ∧ value u v (5*m-v)=0

instance (u v m : Nat) : Decidable (Regular u v m) := by unfold Regular;infer_instance

/-- Count a defective pair once, even if neither flank is losing. -/
def missed (u v m : Nat) := if Regular u v m then 0 else 1

def holes (u v : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if Regular u v (n+1) then holes u v n else (n+1) :: holes u v n

theorem mem_holes : m ∈ holes u v n ↔ 0 < m ∧ m ≤ n ∧ ¬Regular u v m := by
  induction n with
  | zero => simp [holes];omega
  | succ n ih =>
    rw [holes]
    split
    · rw [ih]
      by_cases eq : m=n+1
      · subst m;simp [*]
      rw [show m ≤ n+1 ↔ m ≤ n by omega]
    rw [List.mem_cons,ih]
    by_cases eq : m=n+1
    · subst m;simp [*]
    simp only [eq,false_or,show m ≤ n+1 ↔ m ≤ n by omega]

theorem holes_count (u v n : Nat) : (holes u v n).length=total (missed u v) 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [holes,total_add _ 1 n 1,Nat.add_comm 1 n,total,total,missed]
    split <;> simp [*]

private theorem step (g : Star u v) (pos : 0 < m) (good : Regular u v m)
    (bad : error u v m=1) : (2 ∣ m ∧ error u v (m/2)=1) ∨ (3 ∣ m ∧ error u v (m/3)=1) := by
  apply Classical.byContradiction
  intro no
  have small : v ≤ 4 := by unfold Star at g;omega
  have exact : value u v (5*m)=symbol (odd m) := by
    apply center_rule g.pos.1 g.pos.2 (by omega) good.2 good.1
    · exact core pos
    · intro dv
      rw [GrowthParity.flip (.inl rfl) pos dv,Bool.not_not]
      exact exact_of_no_error (fun e => no (.inl ⟨dv,e⟩))
    intro dv
    rw [GrowthParity.flip (.inr rfl) pos dv,Bool.not_not]
    exact exact_of_no_error (fun e => no (.inr ⟨dv,e⟩))
  simp [error,exact] at bad

theorem ancestor (g : Star u v) (pos : 0 < m) (pure : Probe m) (bad : error u v m=1) :
    ∃ p j y, (p=2 ∨ p=3) ∧ m=p^j*y ∧ 0 < y ∧ ¬Regular u v y := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases good : Regular u v m
    · unfold Probe at pure
      rcases step g pos good bad with ⟨d,e⟩|⟨d,e⟩
      · obtain ⟨p,j,y,prime,eq,py,no⟩ := ih (m/2) (by omega) (by omega)
          (by unfold Probe;omega) e
        by_cases zero : j=0
        · exact ⟨2,1,y,.inl rfl,by rw [zero,Nat.pow_zero,Nat.one_mul] at eq;omega,py,no⟩
        have two : p=2 := by
          rcases prime with ok|rfl
          · exact ok
          have := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ j)) (Nat.dvd_mul_right _ y)
          rw [← eq] at this
          omega
        subst p
        exact ⟨2,j+1,y,.inl rfl,by rw [Nat.pow_succ',Nat.mul_assoc,← eq];omega,py,no⟩
      obtain ⟨p,j,y,prime,eq,py,no⟩ := ih (m/3) (by omega) (by omega)
        (by unfold Probe;omega) e
      by_cases zero : j=0
      · exact ⟨3,1,y,.inr rfl,by rw [zero,Nat.pow_zero,Nat.one_mul] at eq;omega,py,no⟩
      have three : p=3 := by
        rcases prime with rfl|ok
        · have := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ j)) (Nat.dvd_mul_right _ y)
          rw [← eq] at this
          omega
        exact ok
      subst p
      exact ⟨3,j+1,y,.inr rfl,by rw [Nat.pow_succ',Nat.mul_assoc,← eq];omega,py,no⟩
    exact ⟨2,0,m,.inl rfl,by simp,pos,good⟩

def Late (A X p y n : Nat) := X < 2*n ∧ n < X ∧ ∃ j, n=A*(p^j*y)

noncomputable def image (A X p y : Nat) := by
  classical
  exact if h : ∃ n, Late A X p y n then Classical.choose h else 0

private theorem increasing {i j y : Nat} (hp : 1 < p) (lt : i < j) :
    2*(A*(p^i*y)) ≤ A*(p^j*y) := by
  have l := Nat.pow_le_pow_right (by omega : 0 < p) lt
  rw [Nat.pow_succ'] at l
  have low := Nat.le_trans (Nat.mul_le_mul_right _ hp) l
  rw [Nat.mul_left_comm 2 A,← Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)

theorem image_eq {y : Nat} (hp : 1 < p) (h : Late A X p y n) : image A X p y=n := by
  have e : ∃ m, Late A X p y m := ⟨n,h⟩
  unfold image
  rw [dite_eq_left e]
  obtain ⟨l,r,i,eq⟩ := Classical.choose_spec e
  obtain ⟨l',r',j,rfl⟩ := h
  rw [eq] at l r ⊢
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · have := increasing (A := A) (y := y) hp lt;omega
  · rw [same]
  have := increasing (A := A) (y := y) hp gt
  omega

noncomputable def images (u v A X : Nat) :=
  let xs := holes u v ((X-1)/A)
  xs.map (image A X 2) ++ xs.map (image A X 3)

theorem images_size (u v A X : Nat) :
    (images u v A X).length=2*total (missed u v) 1 ((X-1)/A) := by
  simp [images,holes_count,Nat.two_mul]

theorem outside (g : Star u v) (pa : 0 < A) (pos : 0 < m) (pure : Probe m)
    (lo : X < 2*(A*m)) (cap : A*m < X) (no : A*m ∉ images u v A X) :
    value u v (5*m)=symbol (odd m) := by
  apply exact_of_no_error
  intro bad
  obtain ⟨p,j,y,prime,eq,py,hole⟩ := ancestor g pos pure bad
  have hp : 1 < p := by omega
  have yes : Late A X p y (A*m) := ⟨lo,cap,j,by rw [eq]⟩
  have le : y ≤ m := by rw [eq];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have lim : m ≤ (X-1)/A := by rw [Nat.le_div_iff_mul_le pa,Nat.mul_comm];omega
  have member : y ∈ holes u v ((X-1)/A) := mem_holes.mpr ⟨py,by omega,hole⟩
  apply no
  rcases prime with rfl|rfl
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,member,image_eq hp yes⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,member,image_eq hp yes⟩)

end IMark.Long.OffsetGrid.StateCost
