import IMark.Research.SparseTwelveModel
import IMark.Research.RankCuts
import IMark.Research.SparseTwelveBook14
import IMark.Research.SparseTwelveBook23

/-!
# From a zero on a multiple of thirty to one on a multiple of sixty

The second table uses a numerator of six. It therefore applies to
nearby rational scales of the original index. For the multipliers
of thirty and sixty the conclusion takes the form |3*x - d*y| ≤ 4536.
-/

namespace IMark.Long.Train

open Rank TwelveTest

variable {u v n x : Nat}

theorem TwelveNear.scaled (h : TwelveNear u v n) :
    ∃ r m, r < 49 ∧ scale12 r ≤ 2592 ∧ 12 ∣ m ∧ value u v (5*m) = 0 ∧
      6*n ≤ scale12 r*m+54432 ∧ scale12 r*m ≤ 6*n+54432 := by
  obtain ⟨r,m,hr,hs,lo,hi,hd,hz⟩ := h
  have pos : 0 < scale12 r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨r,m,hr,hs,hd,hz,?_,?_⟩
  · have hx := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le lo)
    rw [show (m+20).succ = m+21 by omega,Nat.add_mul,Nat.mul_comm m (scale12 r)] at hx
    omega
  have hx := Nat.mul_le_mul_left (scale12 r) hi
  rw [Nat.mul_add,Nat.mul_comm (scale12 r) (6*n/scale12 r)] at hx
  have hq := Nat.div_mul_le_self (6*n) (scale12 r)
  omega

theorem twelve_of_six (g : Star u v) (hn : 57024 ≤ n) (hd : 6 ∣ n)
    (hp : value u v (5*n) = 0) : TwelveNear u v n := by
  by_cases ht : 12 ∣ n
  · refine ⟨8,n,by decide,by decide,?_,?_,ht,hp⟩ <;>
      rw [show scale12 8 = 6 by decide] <;> omega
  apply Classical.byContradiction
  intro no
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let w : Witness := ⟨1,4,n,by decide,by decide,rfl,hn,hd,ht,hp,no⟩
    exact TwelveTest.Game14.impossible w.models
  · let w : Witness := ⟨2,3,n,by decide,by decide,rfl,hn,hd,ht,hp,no⟩
    exact TwelveTest.Game23.impossible w.models

theorem sixty_of_thirty (g : Star u v) (hx : 9504 ≤ x) (hp : value u v (30*x) = 0) :
    ∃ d y, 0 < d ∧ d ≤ 2592 ∧ value u v (60*y) = 0 ∧
      3*x ≤ d*y+4536 ∧ d*y ≤ 3*x+4536 := by
  have he : value u v (5*(6*x)) = 0 := by rwa [← Nat.mul_assoc]
  obtain ⟨r,_,_,hs,⟨y,rfl⟩,hz,lo,hi⟩ :=
    (twelve_of_six g (by omega) (Nat.dvd_mul_right _ x) he).scaled
  have pos : 0 < scale12 r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have eq : scale12 r*(12*y) = 12*(scale12 r*y) := by ac_rfl
  rw [eq] at lo hi
  exact ⟨scale12 r,y,pos,hs,by rwa [← Nat.mul_assoc] at hz,by omega,by omega⟩

end IMark.Long.Train
