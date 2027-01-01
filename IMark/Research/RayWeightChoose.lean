import IMark.Research.RayWeightProbe

/-!
# Finding two safe samples at a prescribed separation

If 0 < H < n² and 6 divides H, some p in {2,3} occurs in H to
an exact power P ≤ n. Take D=pP and choose m in the prescribed
residue modulo 5 with m/D congruent to one modulo 6. Then m and
m+H have adjacent p-adic orders and no factor of the other prime.
Of three candidates separated by 60D, at most one fails each
of the two safety tests.
-/

namespace IMark.Long.OffsetGrid.WeightPair

open GrowthWeight

variable {n x y z H D Q p a : Nat}

private theorem factorize (hp : 1 < p) (h : 0 < H) :
    ∃ a z, H=p^a*z ∧ ¬p ∣ z := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    by_cases dv : p ∣ H
    · obtain ⟨m,e⟩ := dv
      have pos : 0 < m := by
        by_cases l : m=0
        · rw [l,Nat.mul_zero] at e;omega
        omega
      have lt : m < H := by
        rw [e]
        simpa using Nat.mul_lt_mul_of_pos_right hp pos
      obtain ⟨a,z,eq,u⟩ := ih m lt pos
      exact ⟨a+1,z,by rw [e,eq,Nat.pow_succ',Nat.mul_assoc],u⟩
    exact ⟨0,H,by simp,dv⟩

theorem short_factor (h : 0 < H) (bound : H < n^2) :
    ∃ p a z, (p=2 ∨ p=3) ∧ H=p^a*z ∧ ¬p ∣ z ∧ p^a ≤ n := by
  obtain ⟨i,x,e,u⟩ := factorize (by decide : 1 < 2) h
  obtain ⟨j,y,f,v⟩ := factorize (by decide : 1 < 3) h
  by_cases small : 2^i ≤ n
  · exact ⟨2,i,x,.inl rfl,e,u,small⟩
  refine ⟨3,j,y,.inr rfl,f,v,?_⟩
  apply Nat.le_of_not_gt
  intro big
  have dvd : 2^i*3^j ∣ H :=
    (((by decide : Nat.Coprime 2 3).pow_left i).pow_right j).mul_dvd_of_dvd_of_dvd
      ⟨x,e⟩ ⟨y,f⟩
  have le := Nat.le_of_dvd h dvd
  have low := Nat.mul_le_mul (by omega : n ≤ 2^i) (by omega : n ≤ 3^j)
  rw [Nat.pow_two] at bound
  omega

private theorem one_bad (big : 320*D < Q) (lo : x+60*D ≤ y) (hi : y ≤ x+120*D)
    (pos : 0 < D) (bad : Near Q D x) : ¬Near Q D y := by
  obtain ⟨s,l,_,_⟩ := bad
  rintro ⟨t,r,_,_⟩
  have := Nat.le_of_dvd (by omega : 0 < t-s) (Nat.dvd_sub r l)
  omega

private theorem choose_pair (big : 320*D < Q) (pos : 0 < D) (x H : Nat) :
    ∃ j, j ≤ 2 ∧ ¬Near Q D (x+60*D*j) ∧ ¬Near Q D (x+60*D*j+H) := by
  have single (x : Nat) {i j : Nat} (lt : i < j) (top : j ≤ 2)
      (bad : Near Q D (x+60*D*i)) : ¬Near Q D (x+60*D*j) := by
    have t := Nat.mul_le_mul_left (60*D) lt
    rw [Nat.mul_succ] at t
    have := Nat.mul_le_mul_left (60*D) top
    exact one_bad big (by omega) (by omega) pos bad
  have second {i j : Nat} (lt : i < j) (top : j ≤ 2)
      (bad : Near Q D (x+60*D*i+H)) : ¬Near Q D (x+60*D*j+H) := by
    rw [Nat.add_right_comm] at bad ⊢
    exact single (x+H) lt top bad
  by_cases left : Near Q D (x+60*D*0)
  · by_cases a : Near Q D (x+60*D*1+H)
    · exact ⟨2,by decide,single x (by decide) (by decide) left,second (by decide) (by decide) a⟩
    exact ⟨1,by decide,single x (by decide) (by decide) left,a⟩
  by_cases right : Near Q D (x+60*D*0+H)
  · by_cases b : Near Q D (x+60*D*1)
    · exact ⟨2,by decide,single x (by decide) (by decide) b,second (by decide) (by decide) right⟩
    exact ⟨1,by decide,b,second (by decide) (by decide) right⟩
  exact ⟨0,by decide,left,right⟩

private theorem choose_core (pos : 0 < D) (unit : ¬5 ∣ D) (x : Nat) :
    ∃ z, z%6=1 ∧ x < D*z ∧ D*z ≤ x+30*D ∧ (D*z)%5=x%5 := by
  obtain ⟨s,_,_,eq⟩ := align x unit
  let r := 1+6*((s+4)%5)
  have small : D*r ≤ 30*D := by
    rw [Nat.mul_comm 30]
    exact Nat.mul_le_mul_left _ (by unfold r;omega)
  let i := (x+30*D-D*r)/(30*D)
  have lo : 30*D*i ≤ x+30*D-D*r := Nat.mul_div_le _ _
  have hi : x+30*D-D*r < 30*D*(i+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_succ] at hi
  have e : D*(r+30*i)=D*r+30*D*i := by rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm D 30]
  refine ⟨r+30*i,by unfold r;omega,by rw [e];omega,by rw [e];omega,?_⟩
  rw [Nat.mul_mod,show (r+30*i)%5=s%5 by unfold r;omega,← Nat.mul_mod,eq]

theorem safe_pair (pos : 0 < D) (unit : ¬5 ∣ D) (big : 320*D < Q) (x H : Nat) :
    ∃ z, z%6=1 ∧ x < D*z ∧ D*z ≤ x+150*D ∧ (D*z)%5=x%5 ∧
      ¬Near Q D (D*z) ∧ ¬Near Q D (D*z+H) := by
  obtain ⟨r,core,low,cap,res⟩ := choose_core pos unit x
  obtain ⟨j,le,f,g⟩ := choose_pair big pos (D*r) H
  have e : D*(r+60*j)=D*r+60*D*j := by rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm D 60]
  have := Nat.mul_le_mul_left (60*D) le
  refine ⟨r+60*j,by omega,by rw [e];omega,by rw [e];omega,?_,by rwa [e],by rwa [e]⟩
  rw [Nat.mul_mod,show (r+60*j)%5=r%5 by omega,← Nat.mul_mod,res]

theorem other_core (prime : p=2 ∨ p=3) (h : 6 ∣ H) (e : H=p^a*z)
    (unit : ¬p ∣ z) (r : x%6=1) : Core (p*x+z) := by
  unfold Core
  rcases prime with rfl|rfl
  · have d : 3 ∣ z := ((by decide : Nat.Coprime 3 2).pow_right a).dvd_of_dvd_mul_left
      (by rw [← e];omega)
    omega
  have d : 2 ∣ z := ((by decide : Nat.Coprime 2 3).pow_right a).dvd_of_dvd_mul_left
    (by rw [← e];omega)
  omega

end IMark.Long.OffsetGrid.WeightPair
