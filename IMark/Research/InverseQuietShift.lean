import IMark.Research.InverseQuietRows

/-!
# Recentering genuine inverse arrays

A displacement must respect the two divisions on the entire finite box.
Moving the row (i,j) by 5·6^N·2^i·3^j does this when N dominates the box.
Taking a subsequential limit gives a new genuine array. Eventual conditions
on individual rows need no uniform starting offset.
-/

namespace IMark.Long.Inverse.Quiet

open Rank

variable {u v K N n q t : Nat} {i j : Int} {X Y : Plane}

def shifted (X : Plane) (N : Nat) : Plane :=
  fun i j t => X i j (center N 1 i j+t)

private theorem factor (hn : N ≤ n) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
    center N (q*6^(n-N)) i j = center n q i j := by
  have two : ((n:Int)+i).toNat = n-N+((N:Int)+i).toNat := by omega
  have three : ((n:Int)+j).toNat = n-N+((N:Int)+j).toNat := by omega
  unfold center
  rw [two,three,Nat.pow_add,Nat.pow_add,show (6:Nat) = 2*3 by rfl,Nat.mul_pow]
  ac_rfl

private theorem subtract (hn : N ≤ n) (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
    center N (q*6^(n-N)-1) i j = center n q i j - center N 1 i j := by
  rw [← factor hn hi hj]
  unfold center
  rw [Nat.mul_sub,Nat.sub_mul,Nat.sub_mul]

/-- A shift on a finite square is realized by a new common multiplier.
We do not assert that this multiplier is one, even if the source was smooth. -/
theorem realize (a : Real u v X) (hn : 2*K+1 ≤ N) :
    ∃ r, 0 < r ∧ Fits u v K N r (shifted X N) := by
  let B := 5*1*2^(N+K)*3^(N+K)
  obtain ⟨n,q,big,pos,_,box⟩ := a (B+N+K)
  have grow : 1 < q*6^(n-N) := by
    have step := Nat.pow_le_pow_right (by decide : 0 < 6) (by omega : 1 ≤ n-N)
    have up := Nat.le_mul_of_pos_left (6^(n-N)) pos
    omega
  refine ⟨q*6^(n-N)-1,by omega,?_⟩
  intro i j t hi hj ht
  have bound : center N 1 i j ≤ B := by
    unfold center B
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (by omega))) (Nat.pow_le_pow_right (by decide) (by omega))
  have eq := box i j (center N 1 i j+t) (by omega) (by omega) (by omega)
  unfold picture at eq ⊢
  unfold shifted
  rw [subtract (by omega : N ≤ n) (by omega) (by omega),Nat.sub_sub]
  exact eq

/-- Every prescribed finite set of offsets reappears, arbitrarily far
to the left, in the corresponding rows of the old array. -/
def Recenter (X Y : Plane) :=
  ∀ K B, ∃ n, B ≤ n ∧ ∀ i j : Int, ∀ t : Nat, i.natAbs ≤ K → j.natAbs ≤ K →
    t ≤ K → shifted X n i j t = Y i j t

theorem recenter (a : Real u v X) : ∃ Y, Real u v Y ∧ Recenter X Y := by
  let D := fun n => Sample.mk (shifted X n) (fun _ => false)
  obtain ⟨L,lim⟩ := compact D
  refine ⟨L.grid,?_,?_⟩
  · intro K
    obtain ⟨n,hn,eq⟩ := lim K (2*K+1)
    obtain ⟨q,hq,fit⟩ := realize a hn
    refine ⟨n,q,hn,hq,trivial,?_⟩
    intro i j t hi hj ht
    exact (fit i j t hi hj ht).trans (eq i j t hi hj ht).1
  intro K B
  obtain ⟨n,hn,eq⟩ := lim K B
  exact ⟨n,hn,fun i j t hi hj ht => (eq i j t hi hj ht).1⟩

theorem Recenter.source (a : Recenter X Y) (i j : Int) (t B : Nat) :
    ∃ m, B < m ∧ 5 ∣ m ∧ X i j (m+t) = Y i j t := by
  let K := i.natAbs+j.natAbs+t+B
  obtain ⟨n,hn,eq⟩ := a K (2*K+1)
  have hi : i.natAbs ≤ K := by unfold K; omega
  have large := center_size (j := j) hn (by decide : 0 < (1:Nat)) hi
  refine ⟨center n 1 i j,Nat.lt_of_le_of_lt (by unfold K; omega : B ≤ K) large,?_,?_⟩
  · unfold center
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right 5 1) _) _
  exact eq i j t hi (by unfold K; omega) (by unfold K; omega)

def standardGrid (u : Nat) : Plane := fun _ _ => ordinary u

theorem standard_real (g : Star u v) (a : Real u v X) (w : Five X) :
    Real u v (standardGrid u) := by
  obtain ⟨Y,b,move⟩ := recenter a
  have h := a.law g
  have eq : Y = standardGrid u := by
    funext i j t
    obtain ⟨m,big,d,e⟩ := move.source i j t 4
    rw [← e, left g h w (by omega)]
    change ordinary u (m+t) = ordinary u t
    unfold ordinary
    rw [show (m+t)%5=t%5 by omega]
  exact eq ▸ b

/-- Only one moving offset per row is needed here. -/
def Along (X : Plane) :=
  ∀ i j, ∃ B, ∀ n, B ≤ n → X i j (center n 1 i j) = false

theorem along (g : Star u v) (a : Real u v X) (w : Along X) :
    Real u v (standardGrid u) := by
  obtain ⟨Y,b,move⟩ := recenter a
  have clean : Clear Y := by
    intro i j
    obtain ⟨B,ok⟩ := w i j
    obtain ⟨n,hn,eq⟩ := move (i.natAbs+j.natAbs) B
    exact (eq i j 0 (by omega) (by omega) (by omega)).symm.trans (ok n hn)
  exact standard_real g b (five_of_clear g (b.law g) clean)

/-- The offsets at which one starts checking may depend on both exponents. -/
theorem eventually (g : Star u v) (a : Real u v X)
    (w : ∀ i j, ∃ B, ∀ t, B ≤ t → 5 ∣ t → X i j t = false) :
    Real u v (standardGrid u) := by
  obtain ⟨Y,b,move⟩ := recenter a
  have clean : Clear Y := by
    intro i j
    obtain ⟨B,ok⟩ := w i j
    obtain ⟨m,big,d,eq⟩ := move.source i j 0 B
    exact eq.symm.trans (ok m (by omega) d)
  exact standard_real g b (five_of_clear g (b.law g) clean)

theorem five_standard (g : Star u v) : Five (standardGrid u) := by
  intro i j
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem no_bound_along (g : Star u v) (a : Real u v X) (w : Along X) :
    ¬∃ c, PaperBound u v c := no_bound g (along g a w) (five_standard g)

theorem no_bound_eventually (g : Star u v) (a : Real u v X)
    (w : ∀ i j, ∃ B, ∀ t, B ≤ t → 5 ∣ t → X i j t = false) :
    ¬∃ c, PaperBound u v c := no_bound g (eventually g a w) (five_standard g)

end IMark.Long.Inverse.Quiet
