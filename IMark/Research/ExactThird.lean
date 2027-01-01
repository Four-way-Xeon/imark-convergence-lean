import IMark.Research.ThirdLayers
import IMark.Research.OddThirdTail

/-!
# From the first heap on each exact layer

When v ≥ 3u, the alternating labels below the common power of three
have only simple boundary exceptions. In particular, if u=3^(j+1)
with j even, the layer just below u has no boundary exceptions:
at 3^j n for n prime to three the losing positions are precisely
the odd ones.
-/

namespace IMark.Long.ExactThird

open Tracks ThirdLayers ThirdTail

variable {u v n j : Nat}

def Even (u v j : Nat) := ∀ n, Exact j n →
  (2 ∣ n → value u v n = 0 → n < u ∧ 4 ∣ n) ∧
  (¬2 ∣ n → n < u ∨ 4 ∣ n+u → value u v n = 0)

def Odd (u v j : Nat) := ∀ n, Exact j n →
  (¬2 ∣ n → value u v n ≠ 0) ∧ (2 ∣ n → ¬4 ∣ n → value u v n = 0)

private theorem lose (left : u ≤ n → value u v (n-u) ≠ 0)
    (right : v ≤ n → value u v (n-v) ≠ 0) (half : 2 ∣ n → value u v (n/2) ≠ 0)
    (third : 3 ∣ n → value u v (n/3) ≠ 0) : value u v n = 0 := by
  rw [value_eq,mex_eq_zero_iff]
  intro h
  obtain ⟨q,hq,z⟩ := List.mem_map.mp h
  have div : q ∉ divisions [2,3] n := by
    intro e
    obtain ⟨d,hd,_,_,dv,rfl⟩ := mem_divisions.mp e
    simp at hd
    rcases hd with rfl|rfl
    · exact half dv z
    exact third dv z
  unfold moves IMark.moves at hq
  split at hq <;> split at hq <;> simp only [List.mem_cons] at hq <;> grind

private theorem initial (g : Cone u v) : Even u v 0 := by
  have ⟨hu,ratio,ou,ov,du,dv⟩ := g
  intro n e
  have unit : ¬3 ∣ n := by simpa using e.2
  refine ⟨fun even z => ThirdTail.even g unit even z,?_⟩
  intro odd good
  apply lose
  · intro l z
    have := ThirdTail.even g (n := n-u) (by omega) (by omega) z
    omega
  · intro l z
    have := ThirdTail.even g (n := n-v) (by omega) (by omega) z
    omega
  · omega
  omega

private theorem next_even (g : Cone u v) (du : 3^(j+2) ∣ u) (dv : 3^(j+2) ∣ v)
    (old : Odd u v j) : Even u v (j+1) := by
  have ⟨hu,ratio,ou,ov,_,_⟩ := g
  have forbid (m : Nat) (e : Exact (j+1) m) (two : 2 ∣ m) (four : ¬4 ∣ m) :
      value u v m ≠ 0 := by
    have := e.third.1
    have z := (old _ e.third.2).2 (by omega) (by omega)
    exact fun hit => quotient_ne (.inr rfl) (by omega)
      (by rwa [show 3*(m/3) = m by omega]) z
  have odd (m : Nat) (e : Exact (j+1) m) (o : ¬2 ∣ m) (good : m < u ∨ 4 ∣ m+u) :
      value u v m = 0 := by
    apply lose
    · exact fun h => forbid _ (e.sub du h) (by omega) (by omega)
    · exact fun h => forbid _ (e.sub dv h) (by omega) (by omega)
    · omega
    exact fun d => (old _ e.third.2).1 (by omega)
  intro n e
  refine ⟨?_,odd n e⟩
  intro two z
  have four : 4 ∣ n := Classical.byContradiction fun bad => forbid _ e two bad z
  refine ⟨?_,four⟩
  by_cases h : u ≤ n
  · have := sub_u_ne hu h z (odd _ (e.sub du h) (by omega) (by omega))
    contradiction
  omega

private theorem next_odd (g : Cone u v) (du : 3^(j+2) ∣ u) (dv : 3^(j+2) ∣ v)
    (old : Even u v j) : Odd u v (j+1) := by
  have ⟨hu,ratio,ou,ov,_,_⟩ := g
  intro n e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have div := e.third.1
    constructor
    · intro odd z
      by_cases a : n < u ∨ 4 ∣ n/3+u
      · have hit := (old _ e.third.2).2 (by omega) (by omega)
        exact quotient_ne (.inr rfl) (by omega)
          (by rwa [show 3*(n/3) = n by omega]) hit
      exact sub_u_ne hu (by omega) z
        ((ih _ (by omega) (e.sub du (by omega))).2 (by omega) (by omega))
    intro two four
    apply lose
    · exact fun h => (ih _ (by omega) (e.sub du h)).1 (by omega)
    · exact fun h => (ih _ (by omega) (e.sub dv h)).1 (by omega)
    · exact fun h => (ih _ (by omega) (e.half h)).1 (by omega)
    intro _ z
    have := (old _ e.third.2).1 (by omega) z
    omega

theorem layers (g : Cone u v) (du : 3^(j+1) ∣ u) (dv : 3^(j+1) ∣ v) :
    (2 ∣ j → Even u v j) ∧ (¬2 ∣ j → Odd u v j) := by
  induction j with
  | zero => exact ⟨fun _ => initial g,by omega⟩
  | succ j ih =>
    have d := Nat.pow_dvd_pow 3 (show j+1 ≤ j+2 by omega)
    have old := ih (Nat.dvd_trans d du) (Nat.dvd_trans d dv)
    exact ⟨fun _ => next_even g du dv (old.2 (by omega)),
      fun _ => next_odd g du dv (old.1 (by omega))⟩

theorem penultimate (g : Cone u v) (du : u = 3^(j+1)) (dv : 3^(j+1) ∣ v)
    (even : 2 ∣ j) (e : Exact j n) : value u v n = 0 ↔ ¬2 ∣ n := by
  have left : 3^(j+1) ∣ u := du ▸ Nat.dvd_refl _
  have h := (layers g left dv).1 even
  have ⟨hu,ratio,ou,ov,_,_⟩ := g
  have cut (m : Nat) (l : Exact j m) (two : 2 ∣ m) : value u v m ≠ 0 := by
    intro z
    obtain ⟨small,four⟩ := (h _ l).1 two z
    obtain ⟨q,eq⟩ := l.1
    have qsmall : q < 3 := by
      rw [eq,du,Nat.pow_succ] at small
      exact Nat.lt_of_mul_lt_mul_left small
    have pos : 0 < q := by
      have bad := l.2
      by_cases zero : q=0
      · rw [eq,zero,Nat.mul_zero] at bad
        exact False.elim (bad (Nat.dvd_zero _))
      omega
    have par := pow_odd j
    rw [eq,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod] at four
    have : q=1 ∨ q=2 := by omega
    rcases this with rfl|rfl <;> simp at four <;> omega
  refine ⟨fun z d => cut _ e d z,?_⟩
  intro o
  apply lose
  · exact fun l => cut _ (e.sub left l) (by omega)
  · exact fun l => cut _ (e.sub dv l) (by omega)
  · omega
  intro d
  cases j with
  | zero => have := e.2; simp at this; contradiction
  | succ j =>
    have down := Nat.pow_dvd_pow 3 (show j+1 ≤ j+2 by omega)
    have old := (layers g (Nat.dvd_trans down left) (Nat.dvd_trans down dv)).2 (by omega)
    exact (old _ e.third.2).1 (by omega)

end IMark.Long.ExactThird
