import IMark.Research.Transfer14FrontEightBridge
import IMark.Research.ComplexityRectangle

/-!
# Scale bounds for the two-direction test

After k+4 stages of room, the signal square gives a protected grid
of depth k. The required enlargement is 2^(4(k+4)) 3^(3(k+4)), i.e.
432^(k+4). Thus a uniform bound would force runs of eight at smooth
multiples with a polynomial bound on the multiplier.
-/

namespace IMark.Long.Train.Eight

open Cone ProtectedGrid

variable {h i j k c w x : Nat}

def Dilate (w h : Nat) := X (432^w*h)

def NearScale (w h : Nat) : Prop :=
  ∃ a b m, 1 ≤ a ∧ 1 ≤ b ∧ 2^a*3^b ≤ 6^7*432^w ∧
    2^a*3^b*h ≤ m+205 ∧ m ≤ 2^a*3^b*h+285 ∧ m%5 = (2^a*3^b*h)%5 ∧ Stream m

private theorem expand (w : Nat) : 432^w = 2^(4*w)*3^(3*w) := by
  rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]

private theorem shrink (hi : i ≤ 4*w) (hj : j ≤ 3*w) :
    432^w = 2^i*3^j*(2^(4*w-i)*3^(3*w-j)) := by
  rw [expand]
  calc
    _ = (2^i*2^(4*w-i))*(3^j*3^(3*w-j)) := by
      rw [← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
    _ = _ := by ac_rfl

private theorem quotient (hi : i ≤ 4*w) (hj : j ≤ 3*w) :
    Q (Dilate w h) i j = X (2^(4*w-i)*3^(3*w-j)*h) := by
  have eq : Dilate w h = 2^i*(3^j*X (2^(4*w-i)*3^(3*w-j)*h)) := by
    unfold Dilate X
    rw [shrink hi hj]
    ac_rfl
  rw [Q,eq,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

private theorem descend (hi : i ≤ 4*w) (hj : j ≤ 3*w)
    (z : Near (2^(4*w-i)*3^(3*w-j)*h)) : NearScale w h := by
  obtain ⟨r,m,ha,hb,l,u,e,t⟩ := z
  let a := 7-r/8+(4*w-i)
  let b := 7-r%8+(3*w-j)
  have eq : 2^a*3^b = factor r*(2^(4*w-i)*3^(3*w-j)) := by
    unfold a b factor
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  refine ⟨a,b,m,by unfold a; omega,by unfold b; omega,?_,?_,?_,?_,t⟩
  · have max : ∀ p : Fin 64, factor p.val ≤ 6^7 := by decide +kernel
    have le : 2^(4*w-i)*3^(3*w-j) ≤ 432^w := by
      rw [expand]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [eq]
    exact Nat.mul_le_mul (max ⟨r,by omega⟩) le
  · rwa [eq,Nat.mul_assoc]
  · rwa [eq,Nat.mul_assoc]
  · rwa [eq,Nat.mul_assoc]

theorem room (hh : 35 ≤ h) (absent : ¬ NearScale w h) :
    basis.Room Good (Dilate w h) w := by
  intro i j hi hj
  simp only [basis,Basis.left,Basis.low] at hi hj
  have h₁ : i ≤ 4*w := by omega
  have h₂ : j ≤ 3*w := by omega
  have hp : 0 < 2^(4*w-i)*3^(3*w-j) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have big := Nat.le_trans hh (Nat.le_mul_of_pos_left h hp)
  exact ⟨⟨_,big,fun bad => absent (descend h₁ h₂ bad)⟩,quotient h₁ h₂⟩

theorem alternative_of_check (checked : CheckPush) (hh : 35 ≤ h)
    (z : value 1 4 (Dilate (k+4) h) = 0) :
    NearScale (k+4) h ∨ ∃ m r, Marked 1 4 k m r := by
  by_cases hit : NearScale (k+4) h
  · exact .inl hit
  exact .inr ((test checked).marked (room hh hit) z)

def depth (c : Nat) := (c+44).log2+6

def limit (c : Nat) := 72*(6^7*432^depth c)*(MultipleDensity.scale 4 c)^2

def Slope (c s : Nat) : Prop :=
  s ≤ limit c ∧ ∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ s = 2^a*3^b

theorem polynomial (c : Nat) : limit c ≤ 72*(6^7*432^6)*(c+44)^11 := by
  have p : 432^(c+44).log2 ≤ (c+44)^9 := by
    calc
      _ ≤ (2^9)^(c+44).log2 := Nat.pow_le_pow_left (by decide) _
      _ = (2^(c+44).log2)^9 := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have q : MultipleDensity.scale 4 c ≤ c+44 := by unfold MultipleDensity.scale; omega
  unfold limit depth
  rw [Nat.pow_add]
  calc
    _ ≤ 72*(6^7*((c+44)^9*432^6))*(c+44)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)))
        (Nat.pow_le_pow_left q _)
    _ = _ := by rw [show 11 = 9+2 by decide,Nat.pow_add]; ac_rfl

private theorem hit (checked : CheckPush) (hc : PaperBound 1 4 c) (hh : 35 ≤ h)
    (z : value 1 4 (Dilate (depth c) h) = 0) : NearScale (depth c) h := by
  rcases alternative_of_check checked (k := (c+44).log2+2) hh z with t|⟨_,_,m⟩
  · exact t
  have delay := m.bound (Or.inl ⟨rfl,rfl⟩) hc
  have small : c+44 < 2^((c+44).log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at small
  omega

theorem raw_of_check (checked : CheckPush) (hc : PaperBound 1 4 c) (hx : 0 < x) :
    ∃ s m, Slope c s ∧ s*x ≤ m+205 ∧ m ≤ s*x+285 ∧ m%5 = (s*x)%5 ∧ Stream m := by
  obtain ⟨a,b,cap,box⟩ := MultipleDensity.small_rectangle (by decide) (by decide)
    (by decide) hc
  obtain ⟨i,hi,j,hj,hz⟩ := box (Dilate (depth c) (36*x))
    (by
      unfold Dilate X
      exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)))
  let d := 2^i*3^j
  have pos : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have le : d ≤ 2^a*3^b :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right (by decide) hj)
  have big : 35 ≤ 36*x*d := Nat.le_trans (by omega : 35 ≤ 36*x) (Nat.le_mul_of_pos_right _ pos)
  have z : value 1 4 (Dilate (depth c) (36*x*d)) = 0 := by
    rwa [show Dilate (depth c) (36*x*d) = Dilate (depth c) (36*x)*d by
      unfold Dilate X; ac_rfl]
  obtain ⟨f,g,m,hf,hg,smax,lo,hi,res,run⟩ := hit checked hc big z
  let s := (2^f*3^g)*36*d
  have eq : s*x = 2^f*3^g*(36*x*d) := by unfold s; ac_rfl
  refine ⟨s,m,⟨?_,?_⟩,by rwa [eq],by rwa [eq],by rwa [eq],run⟩
  · have lt := Nat.mul_le_mul smax (Nat.le_trans le cap)
    unfold s limit
    rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right 36 lt)
      (Nat.le_of_eq (by rw [show 72 = 36*2 by decide]; ac_rfl))
  · refine ⟨f+2+i,g+2+j,by omega,by omega,?_⟩
    unfold s d
    rw [Nat.pow_add 2,Nat.pow_add 3,Nat.pow_add 2,Nat.pow_add 3,show 36 = 2^2*3^2 by decide]
    ac_rfl

theorem cover_of_check (checked : CheckPush) (hc : PaperBound 1 4 c) (hx : 0 < x) :
    ∃ s m, Slope c s ∧ s*x ≤ m+41 ∧ m ≤ s*x+57 ∧ Run 1 4 m 8 := by
  obtain ⟨s,m,hs,lo,hi,res,stream⟩ := raw_of_check checked hc (x := 5*x) (by omega)
  rw [Nat.mul_left_comm] at lo hi res
  refine ⟨s,m/5,hs,by omega,by omega,?_⟩
  intro j hj
  rw [show 5*(m/5+j) = m+5*j by omega]
  exact stream j hj

end IMark.Long.Train.Eight
