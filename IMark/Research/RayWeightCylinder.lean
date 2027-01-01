import IMark.Research.RayWeightBlocks

/-!
# Period-five patches inside every digit cylinder

For each residue with unbounded weights one may place the corresponding
translated ordinary phase in every positive cylinder of every base, at
arbitrarily large depths. On a nonzero heavy residue, any arithmetic
progression sampled every fifth term therefore contains arbitrarily
long runs of either outcome in every cylinder.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Rank GrowthSquare ConePhase

variable {u v r b p x d a : Nat}

private theorem mod_six (i : Nat) : 6^i%5=1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- The sample in this cylinder starts in the phase specified by r. -/
theorem phase (g : Star u v) (high : Heavy u v r) (hb : 1 < b)
    (hp : 0 < p) (K L : Nat) :
    ∃ k y, K ≤ k ∧ p*b^k ≤ y ∧ y < (p+1)*b^k ∧ y%5=r ∧ Ordinary u v L y := by
  obtain ⟨C,cover⟩ := windows hb hp 0
  obtain ⟨A,net⟩ := cover K
  obtain ⟨x,big,res,square⟩ := high.square g C L A
  have start := Nat.le_mul_of_pos_left x (Nat.pow_pos (n := C) (by decide : 0 < 6))
  obtain ⟨D,k,bound,tall,win⟩ := net (6^C*x) (by omega)
  have one : D%5=1 := win.residue
  have pos : 0 < D := by omega
  obtain ⟨i,j,eq⟩ := win.smooth
  have ix := Nat.lt_pow_self (n := i) (by decide : 1 < 2)
  have jx := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
  have di := Nat.le_mul_of_pos_right (2^i) (Nat.pow_pos (n := j) (by decide : 0 < 3))
  have dj := Nat.le_mul_of_pos_left (3^j) (Nat.pow_pos (n := i) (by decide : 0 < 2))
  let y := place x (C-i) (C-j)
  have product : D*y = 6^C*x := by
    unfold y place
    rw [eq,show 6^C = 2^C*3^C by rw [← Nat.mul_pow]]
    have two : 2^i*2^(C-i)=2^C := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    have three : 3^j*3^(C-j)=3^C := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    calc
      _ = 2^i*2^(C-i)*(3^j*3^(C-j))*x := by ac_rfl
      _ = _ := by rw [two,three]
  refine ⟨k,y,tall,?_,?_,?_,square _ _ (by omega) (by omega)⟩
  · exact Nat.le_of_mul_le_mul_left (by rw [product];exact win.low) pos
  · exact (Nat.mul_lt_mul_left pos).mp (by rw [product];exact win.high)
  have same := congrArg (·%5) product
  rwa [Nat.mul_mod,one,Nat.one_mul,Nat.mod_mod,Nat.mul_mod,mod_six,
    Nat.one_mul,Nat.mod_mod,res] at same

private theorem choose (g : Star u v) (a : Nat) (z : Bool) :
    ∃ s, 0 < s ∧ s < 5 ∧
      ((a+5-s)%5 = u ∨ (a+5-s)%5 = v ↔ z = true) := by
  have table : ∀ i : Fin 5, ∀ t : Bool, ∃ j : Fin 5, 0 < j.val ∧
      ((i.val+5-j.val)%5 = u ∨ (i.val+5-j.val)%5 = v ↔ t = true) := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨j,hj,t⟩ := table ⟨a%5,by omega⟩ z
  refine ⟨j,hj,j.isLt,?_⟩
  rw [show (a+5-j.val)%5=(a%5+5-j.val)%5 by omega]
  exact t

/-- All indices are now progression indices. No condition on the
progression's offset is needed. -/
theorem samples (g : Star u v) (high : Heavy u v r) (hr : 0 < r)
    (hb : 1 < b) (hp : 0 < p) (hd : 0 < d) (five : 5 ∣ d)
    (a K L : Nat) (z : Bool) :
    ∃ k n, K ≤ k ∧ p*b^k ≤ n ∧ n+L < (p+1)*b^k ∧
      ∀ i, n ≤ i → i ≤ n+L → (value u v (d*i+a)=0 ↔ z=true) := by
  obtain ⟨s,lo,hi,choice⟩ := choose g a z
  let T := d*(p*b^3)
  let W := d*(L+1)+a
  obtain ⟨k,y,large,left,right,tag,ord⟩ := phase g (high.units hr lo hi) hb
    (show 0 < T from Nat.mul_pos hd (Nat.mul_pos hp (Nat.pow_pos (by omega))))
    (K+W) W
  let n := y/d+1
  have bottom : y < d*n := Nat.lt_mul_div_succ y hd
  have top : d*n ≤ y+d := by
    unfold n
    rw [Nat.mul_succ]
    have := Nat.mul_div_le y d
    omega
  have low : p*b^(3+k) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.pow_add,← Nat.mul_assoc p,← Nat.mul_assoc d]
    exact Nat.le_trans left (Nat.le_of_lt bottom)
  have upper : n+L < (p+1)*b^(3+k) := by
    have room := Nat.lt_pow_self (n := k) hb
    have enough : 2*b^k ≤ d*b^3*b^k := by
      have a₀ := Nat.lt_pow_self (n := 3) hb
      have a₁ := Nat.le_mul_of_pos_left (b^3) hd
      exact Nat.mul_le_mul_right _ (by omega)
    have e : d*((p+1)*b^(3+k))=T*b^k+d*b^3*b^k := by
      unfold T
      rw [Nat.pow_add,Nat.succ_mul p,Nat.mul_add]
      ac_rfl
    apply (Nat.mul_lt_mul_left hd).mp
    rw [e,Nat.mul_add]
    rw [Nat.succ_mul] at right
    unfold W at large
    rw [Nat.mul_succ] at large
    omega
  refine ⟨3+k,n,by omega,low,upper,?_⟩
  intro i start stop
  have l := Nat.mul_le_mul_left d start
  have h := Nat.mul_le_mul_left d stop
  rw [Nat.mul_add] at h
  have cap : d*i+a-y ≤ W := by unfold W; rw [Nat.mul_succ];omega
  have rule := ord _ cap
  have div : 5 ∣ d*i := Nat.dvd_mul_right_of_dvd five _
  rw [Nat.add_sub_of_le (by omega : y ≤ d*i+a),
    show (d*i+a-y)%5=(a+5-s)%5 by omega] at rule
  exact rule.trans choice

end IMark.Long.OffsetGrid.WeightPrefix
