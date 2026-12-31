import IMark.Research.RankWeightCost
import IMark.Research.FiveTest

/-!
# Pointwise convergence and the asymptotic slope of projection weights

For both starred games the projection weights are sublinear exactly
when the game is pointwise convergent. Away from multiples of five they
are always sublinear. When there is a last zero L among multiples of
five, the slope along that progression is precisely 1/(2L).

A weight measures one source of long disagreement. These results do not
identify it with the full waiting time for all guesses.
-/

namespace IMark.Long.OffsetGrid

open Rank

variable {u v m n r k L : Nat}

private theorem align (hr : 5 ∣ m ↔ 5 ∣ r) :
    ∃ c, Factor c ∧ (c*m)%5 = r%5 := by
  by_cases h₁ : (1*m)%5 = r%5
  · exact ⟨1,.one,h₁⟩
  by_cases h₂ : (2*m)%5 = r%5
  · exact ⟨2,Factor.one.two,h₂⟩
  by_cases h₄ : (4*m)%5 = r%5
  · exact ⟨4,Factor.one.two.two,h₄⟩
  refine ⟨8,Factor.one.two.two.two,?_⟩
  rw [Nat.mul_mod] at h₁ h₂ h₄ ⊢
  rcases (show m%5 = 0 ∨ m%5 = 1 ∨ m%5 = 2 ∨ m%5 = 3 ∨ m%5 = 4 by omega) with h|h|h|h|h
  all_goals rw [h] at h₁ h₂ h₄ ⊢ <;> omega

private theorem power (k : Nat) : 2*k+1 ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Every positive zero supplies an asymptotic upper bound on the slope
in its orbit of residues modulo five. The extra final factors of three
make the cost of the other divisions negligible. -/
theorem slope_upper (g : Star u v) (hm : 0 < m) (hz : value u v m = 0)
    (hr : 5 ∣ m ↔ 5 ∣ r) (k : Nat) :
    ∃ N, ∀ n, N ≤ n → n%5 = r%5 → k*m*(2*weight u v n+2) ≤ (k+1)*n := by
  have hpow := power k
  have hmod : 5 ∣ 3^k*m ↔ 5 ∣ r := by
    rw [← hr]
    have cop := (show Nat.Coprime 5 3 by decide).pow_right k
    exact ⟨cop.dvd_of_dvd_mul_left,fun h => Nat.dvd_mul_left_of_dvd h _⟩
  obtain ⟨c,hc,ha⟩ := align hmod
  obtain ⟨N,hN⟩ := dense (2*k*m+1) (c*(3^k*m)) (by omega)
    (Nat.mul_pos hc.pos (Nat.mul_pos (by omega) hm))
  refine ⟨N,?_⟩
  intro n hn he
  obtain ⟨a,h₀,le,close⟩ := hN n hn
  let d := a*c
  let t := (n-d*(3^k*m))/5
  have hd := h₀.factor.mul hc
  have lower : d*(3^k*m) ≤ n := by unfold d; rwa [Nat.mul_assoc]
  have eq : d*(3^k*m) + t*5 = n := by
    have rem : d*(3^k*m)%5 = n%5 := by
      unfold d
      rw [Nat.mul_assoc, Nat.mul_mod, h₀.mod, ha, he]
      simp
    unfold t
    omega
  have width : (2*k*m+1)*(t*5) ≤ d*(3^k*m) := by
    have h : (2*k*m+1)*n ≤ (2*k*m+1+1)*(d*(3^k*m)) := by
      unfold d
      rw [Nat.mul_assoc a]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) close
    rw [← eq, Nat.mul_add (2*k*m+1), Nat.succ_mul (2*k*m+1)] at h
    omega
  have gap : 2*(k*m*(2*t)) ≤ n := by
    have h : 2*(k*m*(2*t)) = (2*k*m)*(2*t) := by ac_rfl
    rw [h]
    exact Nat.le_trans (Nat.mul_le_mul (show 2*k*m ≤ 2*k*m+1 by omega)
      (show 2*t ≤ t*5 by omega)) (Nat.le_trans width lower)
  have cost : 2*(k*m*d) ≤ n := by
    rw [show 2*(k*m*d) = d*(2*k*m) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_right m (by omega))) lower
  have h5 : u+v = 5 := by unfold Star at g; omega
  have hw := factor_cost g.pos.1 g.pos.2 h5 hz hd (k := k) eq
  calc
    _ ≤ k*m*(d*(3^k+1)+2*t) := Nat.mul_le_mul_left _ hw
    _ = k*(d*(3^k*m)) + k*m*d + k*m*(2*t) := by
      rw [Nat.mul_add (k*m), Nat.mul_succ d, Nat.mul_add (k*m)]
      ac_rfl
    _ ≤ (k+1)*n := by
      have := Nat.mul_le_mul_left k lower
      rw [Nat.succ_mul k]
      omega

/-- There are arbitrarily large zeros outside the multiples of five,
without any convergence hypothesis. -/
theorem external (g : Star u v) (N : Nat) :
    ∃ m, N ≤ m ∧ ¬ 5 ∣ m ∧ value u v m = 0 := by
  let n := 30*(N+1) + if u = 1 then 7 else 1
  have facts : N+v ≤ n ∧ ¬ 5 ∣ n ∧ ¬ 5 ∣ n-u ∧ ¬ 5 ∣ n-v ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
    unfold n Star at *
    split <;> omega
  have pos := g.pos
  by_cases a : value u v (n-u) = 0
  · exact ⟨_,by omega,facts.2.2.1,a⟩
  by_cases b : value u v (n-v) = 0
  · exact ⟨_,by omega,facts.2.2.2.1,b⟩
  refine ⟨n,by omega,facts.2.1,(Tracks.real_zero_iff pos.1 pos.2 (by omega)).mpr ⟨b,a,?_⟩⟩
  intro h
  rcases Tracks.gate_cases h with h|h <;> omega

private theorem small_at (g : Star u v) (hm : k+1 ≤ m) (hz : value u v m = 0)
    (hr : 5 ∣ m ↔ 5 ∣ r) :
    ∃ N, ∀ n, N ≤ n → n%5 = r%5 → k*weight u v n ≤ n := by
  obtain ⟨N,hN⟩ := slope_upper g (by omega) hz hr 1
  refine ⟨N,?_⟩
  intro n hn he
  have h := hN n hn he
  rw [Nat.one_mul, Nat.mul_add, Nat.mul_left_comm m 2] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : k ≤ m)) (by omega)

theorem away (g : Star u v) (k : Nat) :
    ∃ N, ∀ n, N ≤ n → ¬ 5 ∣ n → k*weight u v n ≤ n := by
  obtain ⟨m,hm,hd,hz⟩ := external g (k+1)
  obtain ⟨a,ha⟩ := small_at g hm hz (r := 1) (by omega)
  obtain ⟨b,hb⟩ := small_at g hm hz (r := 2) (by omega)
  obtain ⟨c,hc⟩ := small_at g hm hz (r := 3) (by omega)
  obtain ⟨d,hd⟩ := small_at g hm hz (r := 4) (by omega)
  refine ⟨a+b+c+d,?_⟩
  intro n hn he
  rcases (show n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 by omega) with h|h|h|h
  · exact ha n (by omega) (by omega)
  · exact hb n (by omega) (by omega)
  · exact hc n (by omega) (by omega)
  · exact hd n (by omega) (by omega)

/-- Integer formulation of w(n) = o(n). -/
def Sublinear (u v : Nat) : Prop :=
  ∀ k, ∃ N, ∀ n, N ≤ n → k*weight u v n ≤ n

theorem pointwise_iff_sublinear (g : Star u v) : Pointwise u v ↔ Sublinear u v := by
  rw [Stars.pointwise_iff_five g]
  constructor
  · intro h k
    obtain ⟨a,ha⟩ := away g k
    obtain ⟨m,hm,hd,hz⟩ := h (k+1)
    obtain ⟨b,hb⟩ := small_at g hm hz (r := 0) (by omega)
    refine ⟨a+b,?_⟩
    intro n hn
    by_cases he : 5 ∣ n
    · exact hb n (by omega) (by omega)
    exact ha n (by omega) he
  intro h L
  apply Classical.byContradiction
  intro he
  let C := L+5
  obtain ⟨N,hN⟩ := h (4*C)
  let n := 5*(N+C)
  have lo := tail_lower (show 5 ≤ C by unfold C; omega)
    (u := u) (v := v) (fun m hd hz => by
      by_cases hm : L ≤ m
      · exact False.elim (he ⟨m,hm,hd,hz⟩)
      unfold C
      omega) (n := n) (by unfold n; omega)
  have hi := hN n (by unfold n; omega)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (weight u v n) C, Nat.one_mul] at lo
  rw [Nat.mul_assoc] at hi
  have := show 2*C < n by unfold n C; omega
  omega

/-- Matching lower and upper bounds for the asymptotic slope 1/(2L).
All quantifiers here concern only the real game. -/
theorem last_slope (g : Star u v) (hl : 5 ≤ L) (hd : 5 ∣ L) (hz : value u v L = 0)
    (h : ∀ m, 5 ∣ m → value u v m = 0 → m ≤ L) (k : Nat) :
    ∃ N, ∀ n, N ≤ n → 5 ∣ n →
      n ≤ (2*weight u v n+1)*L ∧ k*L*(2*weight u v n+2) ≤ (k+1)*n := by
  obtain ⟨N,hN⟩ := slope_upper g (by omega) hz (r := 0) (by omega) k
  exact ⟨N,fun n hn he => ⟨tail_lower hl h he,hN n hn (by omega)⟩⟩

private theorem maximum (g : Star u v) (M : Nat) :
    ∃ L, 5 ≤ L ∧ 5 ∣ L ∧ value u v L = 0 ∧
      ∀ m, m ≤ M → 5 ∣ m → value u v m = 0 → m ≤ L := by
  induction M with
  | zero =>
    refine ⟨5,by decide,by decide,?_,fun m hm _ _ => by omega⟩
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  | succ m ih =>
    obtain ⟨L,hL,hd,hz,h⟩ := ih
    by_cases hi : 5 ≤ m+1 ∧ 5 ∣ m+1 ∧ value u v (m+1) = 0
    · exact ⟨_,hi.1,hi.2.1,hi.2.2,fun _ hn _ _ => hn⟩
    refine ⟨L,hL,hd,hz,?_⟩
    intro i he h₅ hv
    by_cases ht : i = m+1
    · subst i
      omega
    exact h i (by omega) h₅ hv

/-- When pointwise convergence fails, the lower slope is positive.
The last zero among multiples of five exists and determines it exactly. -/
theorem slope_of_failure (g : Star u v) (h : ¬ Pointwise u v) :
    ∃ L, 5 ≤ L ∧ 5 ∣ L ∧ value u v L = 0 ∧
      (∀ m, 5 ∣ m → value u v m = 0 → m ≤ L) ∧
      ∀ k, ∃ N, ∀ n, N ≤ n → 5 ∣ n →
        n ≤ (2*weight u v n+1)*L ∧ k*L*(2*weight u v n+2) ≤ (k+1)*n := by
  rw [Stars.pointwise_iff_five g] at h
  obtain ⟨M,hM⟩ := Classical.not_forall.mp h
  obtain ⟨L,hl,hd,hz,hL⟩ := maximum g M
  have last (m) (h₁ : 5 ∣ m) (h₂ : value u v m = 0) : m ≤ L := by
    by_cases he : M ≤ m
    · exact False.elim (hM ⟨m,he,h₁,h₂⟩)
    exact hL m (by omega) h₁ h₂
  exact ⟨L,hl,hd,hz,last,last_slope g hl hd hz last⟩

end IMark.Long.OffsetGrid
