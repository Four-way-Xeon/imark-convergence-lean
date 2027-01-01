import IMark.Research.RayFloor

/-!
# Effective local estimates for a finite logarithmic slope

A shell law is exact on aligned intervals. For an arbitrary interval,
round the left endpoint first down and then up to the prescribed
grid. Exactly one more or one fewer ternary exponent suffices.
The two cut ends cost at most fourteen units in either direction.
-/

namespace IMark.Long.OutcomeLoss

open Rank Density Cascade

variable {u v D s B M w j p n b : Nat}

/-- Exact loss on each of the contiguous shells of an aligned grid. -/
def ExactShell (u v p B D s : Nat) :=
  ∀ n, B ≤ n → p+5*count u v (D*n-s) (2*(D*n)) = 4*(D*n)

/-- Compare the loss on a given interval to the ternary logarithm of
its endpoint ratio. Both comparisons are exact integer inequalities. -/
def LocalSlope (u v p M : Nat) : Prop :=
  ∀ w j : Nat,
    (3^j*M ≤ M+w → p*j+5*count u v M w ≤ 2*w+p+14) ∧
    (M+w ≤ 3^j*M → 2*w ≤ 5*count u v M w+p*(j+1)+14)

private theorem nested {a t : Nat} (g : Star u v) (lo : a ≤ M) (hi : M+w ≤ a+t) :
    2*w + 5*count u v a t ≤ 2*t + 5*count u v M w + 14 := by
  have left := count_le g a (M-a)
  have right := count_le g (M+w) (a+t-(M+w))
  unfold count at left right ⊢
  rw [show t=M-a+(w+(a+t-(M+w))) by omega,total_add,Nat.add_sub_of_le lo,total_add]
  omega

theorem ExactShell.telescope (h : ExactShell u v p B D s)
    (hn : B ≤ n) (ls : s ≤ D*n) (j : Nat) :
    p*j + 5*count u v (D*n-s) (D*(3^j*n)-D*n) = 2*(D*(3^j*n)-D*n) := by
  induction j with
  | zero => simp [count,total]
  | succ j ih =>
    have large := Nat.le_mul_of_pos_left n (Nat.pow_pos (n := j) (by decide : 0 < 3))
    have big := Nat.mul_le_mul_left D large
    have next := h (3^j*n) (by omega)
    have eq : D*(3^(j+1)*n)-D*n = D*(3^j*n)-D*n + 2*(D*(3^j*n)) := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm D 3]
      omega
    rw [eq,Nat.mul_succ p]
    unfold count at ih next ⊢
    rw [total_add,show D*n-s+(D*(3^j*n)-D*n) = D*(3^j*n)-s by omega]
    omega

theorem ExactShell.local (h : ExactShell u v p B D s) (g : Star u v)
    (hd : 1 ≤ D) (hs : s ≤ D) (big : 2*D ≤ M) (late : D*B ≤ M) :
    LocalSlope u v p M := by
  let n := M/D
  have left : D*n ≤ M := Nat.mul_div_le _ _
  have right : M < D*n+D := by
    have r := Nat.lt_mul_div_succ M hd
    rw [Nat.mul_succ] at r
    exact r
  have enough : B ≤ n := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact late)
  intro w j
  constructor
  · intro up
    cases j with
    | zero =>
      have := count_le g M w
      omega
    | succ j =>
      have st : M+s ≤ D*(n+2) := by rw [Nat.mul_add]; omega
      have cap : D*(n+2) ≤ 3*M := by rw [Nat.mul_add]; omega
      have finish := Nat.mul_le_mul_left (3^j) cap
      rw [Nat.mul_left_comm (3^j) D,← Nat.mul_assoc (3^j) 3,← Nat.pow_succ] at finish
      change D*(3^j*(n+2)) ≤ 3^(j+1)*M at finish
      have growing := Nat.mul_le_mul_left D
        (Nat.le_mul_of_pos_left (n+2) (Nat.pow_pos (n := j) (by decide : 0 < 3)))
      have eq := h.telescope (n := n+2) (by omega) (by omega) j
      have part := nested (a := M) (t := w) (M := D*(n+2)-s)
        (w := D*(3^j*(n+2))-D*(n+2)) g (by omega) (by omega)
      rw [Nat.mul_succ p]
      omega
  intro up
  have cap : M+s ≤ 3*(D*n) := by omega
  have last := Nat.mul_le_mul_left (3^j) cap
  have plus := Nat.le_mul_of_pos_left s (Nat.pow_pos (n := j) (by decide : 0 < 3))
  rw [Nat.mul_add,← Nat.mul_assoc (3^j) 3,← Nat.pow_succ,
    Nat.mul_left_comm (3^(j+1)) D] at last
  have eq := h.telescope enough (by omega) (j+1)
  have part := nested (a := D*n-s) (t := D*(3^(j+1)*n)-D*n)
    (M := M) (w := w) g (by omega) (by omega)
  omega

/-- This threshold depends only on the game and the proposed slope,
never on the unknown additive constant in Linear. -/
def localExponent (u p : Nat) := shellCost u*(10*p+1)+3010

set_option exponentiation.threshold 3000 in
/-- A cutoff for losing multiples of five supplies an aligned grid,
its exact slope and an effective start for the shell identities. -/
theorem exact_of_absence (g : Star u v) (N : Nat) (pos : 1 ≤ N)
    (none : ∀ x, N ≤ x → 5 ∣ x → value u v x ≠ 0) :
    ∃ b q D s : Nat, 1 ≤ b ∧ b ≤ 4*(3^3000*N) ∧ 1 ≤ D ∧ D ≤ 120 ∧ s ≤ D ∧
      Linear u v q ∧ ExactShell u v q b D s := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let b := Phase14.Tail.tailStart N
    have early : b ≤ 3^3000*N := Phase14.Tail.tailStart_le N pos
    have law : Phase14.Tail.Law b := Phase14.Tail.classify_at N none
    have bpos := law.pos
    refine ⟨4*b,_,5,1,by omega,Nat.mul_le_mul_left 4 early,by decide,
      by decide,by decide,Direction.rate14 law,?_⟩
    intro n hn
    have := law.exact (n := n) (by omega)
    rw [show 2*(5*n) = 10*n by omega]
    omega
  let b := Rays.tailStart N
  have early : b ≤ 3^3000*N := Rays.tailStart_le N pos
  have law : Rays.Law b := Rays.classify_at N none
  have bpos := law.pos
  refine ⟨4*b,_,120,6,by omega,Nat.mul_le_mul_left 4 early,by decide,
    by decide,by decide,Direction.rate23 law,?_⟩
  intro n hn
  have := RayCounts.exact_count law (n := n) hn
  rw [show 2*(120*n) = 240*n by omega]
  omega

private theorem capacity {d : Nat} (hd : d ≤ 3000)
    (hb : b ≤ 4*(3^d*slopeCutoff u p)) (hm : 3^(localExponent u p) ≤ M) :
    240*b ≤ M := by
  apply Nat.le_trans _ hm
  have cap := Nat.mul_le_mul_left 240 hb
  rw [← Nat.mul_assoc 240] at cap
  have le := Nat.le_trans cap
    (Nat.mul_le_mul_right _ (by decide : 240*4 ≤ 3^10))
  unfold slopeCutoff at le
  rw [← Nat.pow_add,← Nat.pow_add] at le
  exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by unfold localExponent; omega))

set_option exponentiation.threshold 3000 in
theorem Linear.local (h : Linear u v p) (g : Star u v)
    (hm : 3^(localExponent u p) ≤ M) : LocalSlope u v p M := by
  have pos : 1 ≤ slopeCutoff u p := Nat.pow_pos (by decide)
  obtain ⟨b,q,D,s,bpos,early,hd,upper,hs,lin,shell⟩ :=
    exact_of_absence g _ pos (h.no_centers g)
  have big := capacity (Nat.le_refl _) early hm
  have lower := Nat.mul_le_mul_right b upper
  rw [← unique h lin] at shell
  exact shell.local g hd hs (by omega) (by omega)

end IMark.Long.OutcomeLoss
