import IMark.Research.Transfer14RightClockModel
import IMark.Research.Transfer14RightTwenty
import IMark.Research.Neighbours23Giant

/-!
# A finite obstruction for an arbitrary candidate period

For X missing a required dyadic or ternary factor, an explicit
positive multiple of X enters one of the prohibited residue classes.
Only boundedly many translated sample windows need to be assumed.
-/

namespace IMark.Long.PeriodClock

open Neighbours23 Neighbours23.Reverse SamplePeriod

variable {X d k D p A : Nat}

private theorem raise (hd : 1 < d) (bad : ¬ d^(k+1) ∣ X) :
    ∃ a q, 0 < a ∧ a ≤ d^k ∧ X*a = d^k*q ∧ ¬ d ∣ q := by
  induction k with
  | zero => exact ⟨1,X,by decide,by simp,by simp,by simpa using bad⟩
  | succ k ih =>
    by_cases lower : d^(k+1) ∣ X
    · obtain ⟨q,e⟩ := lower
      refine ⟨1,q,by decide,Nat.pow_pos (by omega),by simpa using e,?_⟩
      rintro ⟨u,rfl⟩
      exact bad ⟨u,by rw [e,Nat.pow_succ d (k+1),Nat.mul_assoc]⟩
    obtain ⟨a,q,pos,le,e,nd⟩ := ih lower
    exact ⟨a*d,q,Nat.mul_pos pos (by omega),by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ le,
      by rw [← Nat.mul_assoc,e,Nat.pow_succ,Nat.mul_right_comm],nd⟩

private theorem two (bad : ¬ 256 ∣ X) :
    ∃ a q, 0 < a ∧ a ≤ 93312 ∧ X*a = modulus*q+residue 0 := by
  obtain ⟨a,q,pos,le,e,nd⟩ := raise (d := 2) (k := 7) (by decide) bad
  change a ≤ 128 at le
  change X*a = 128*q at e
  refine ⟨a*729,q/2,by omega,by omega,?_⟩
  rw [← Nat.mul_assoc,e]
  change 128*q*729 = 186624*(q/2)+93312
  omega

private theorem three (bad : ¬ 729 ∣ X) :
    ∃ a q, 0 < a ∧ a ≤ 124416 ∧ X*a = modulus*q+residue 1 := by
  obtain ⟨a,q,pos,le,e,nd⟩ := raise (d := 3) (k := 5) (by decide) bad
  change a ≤ 243 at le
  change X*a = 243*q at e
  by_cases rem : q%3 = 2
  · refine ⟨a*256,q/3,by omega,by omega,?_⟩
    rw [← Nat.mul_assoc,e]
    change 243*q*256 = 186624*(q/3)+124416
    omega
  refine ⟨a*512,2*(q/3),by omega,by omega,?_⟩
  rw [← Nat.mul_assoc,e]
  change 243*q*512 = 186624*(2*(q/3))+124416
  omega

/-- A translated opening at the tested offsets only. -/
def Copies (X : Nat) := ∀ a, 0 < a → a ≤ 5723136 → Agree (X*a)

private theorem attempt (hx : 0 < X) (copy : Copies X) {m a q : Nat}
    (hm : m < 2) (lo : 0 < a) (hi : a ≤ 124416)
    (eq : X*a = modulus*q+residue m) : Nonempty (Attempt m) := by
  have same := copy (a+5598720) (by omega) (by omega)
  have add : X*(a+5598720) = modulus*(q+30*X)+residue m := by
    rw [Nat.mul_add,eq]
    unfold modulus
    omega
  rw [add] at same
  exact ⟨⟨q+30*X,by omega,hm,same⟩⟩

theorem divisor_of_exclusion (hx : 0 < X) (copy : Copies X)
    (first : Attempt 0 → False) (second : Attempt 1 → False) :
    186624 ∣ X := by
  have dyadic : 256 ∣ X := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,q,lo,hi,e⟩ := two bad
    obtain ⟨w⟩ := attempt hx copy (by decide) lo (by omega) e
    exact first w
  have ternary : 729 ∣ X := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,q,lo,hi,e⟩ := three bad
    obtain ⟨w⟩ := attempt hx copy (by decide) lo hi e
    exact second w
  exact (show Nat.Coprime 256 729 by decide).mul_dvd_of_dvd_of_dvd dyadic ternary

theorem copies_of_pure (dv : D ∣ 20) (pure : Tail 2 3 D 1 0 p) : Copies (D*p) := by
  intro a _ _ t lo _ rem
  have aligned : D ∣ t-1 := Nat.dvd_trans dv (by omega)
  obtain ⟨j,eq⟩ := aligned
  have le : 1 ≤ t := by omega
  have restore : D*j+1 = t := by omega
  have same := pure.shift (Nat.zero_le j) a
  rw [Nat.mul_add,← Nat.mul_assoc D p, Nat.add_comm (D*j),Nat.add_assoc,restore] at same
  exact same

/-- The known losing heap immediately before three times the ray
centre excludes all small smooth multiples of the clock modulus. -/
theorem size_of_divisor (hx : 0 < X) (all : RightAll X) (dv : 186624 ∣ X) :
    1306368 ≤ X ∧ (5 ∣ X → 4665600 ≤ X) := by
  have forbidden : ¬ X ∣ 3*Sparse.rayCenter := by
    intro bad
    obtain ⟨pos,z⟩ := ray_seed bad
    exact all.empty hx _ (Nat.pos_of_mul_pos_left (by omega : 0 < X*(3*Sparse.rayCenter/X))) z
  obtain ⟨k,rfl⟩ := dv
  have cases : ∀ n : Fin 25, 0 < n.val → (n.val < 7 ∨ 5 ∣ n.val) →
      186624*n.val ∣ 3*Sparse.rayCenter := by decide +kernel
  have rule : ¬ (k < 25 ∧ (k < 7 ∨ 5 ∣ k)) :=
    fun e => forbidden (cases ⟨k,e.1⟩ (by change 0 < k; omega) e.2)
  omega

end IMark.Long.PeriodClock
