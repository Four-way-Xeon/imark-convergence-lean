import IMark.Research.EvenAlignedBlocks

/-!
# From odd losses to a class of even losses

On a long block suppose the odd class r modulo 2A is losing.
Then the odd class 3r on the tripled interval is winning, because
subtracting u reaches a class with no losing division option.
At a heap in class 6r modulo 4A, halving now gives a win. Thirding
also gives a win, since the result can halve to the original losing
class. If h is even this forces the whole class 6r to be losing.
-/

namespace IMark.Long.EvenAligned

open Tracks

variable {u v A h d c b L r n m : Nat}

def delay (u v c : Nat) := v+c*(u+v)

def Zone (u v A r b L : Nat) :=
  ∀ n, b ≤ n → n ≤ b+L → n%(4*A) = (6*r)%(4*A) → value u v n = 0

namespace Setup

variable (s : Setup u v A h d c)
include s

theorem force {M : Nat} (dv : M ∣ u+v) (late : b+delay u v c ≤ n)
    (clear : ∀ j, b ≤ j → j ≤ n → j%M = n%M → 0 ∉ divValues u v j) :
    value u v n = 0 := by
  unfold delay at late
  let x := n-c*(u+v)
  have endpt : n = x+c*(u+v) := by unfold x;omega
  have clean (j : Nat) (_ : 0 < j) (hj : j ≤ c) :
      0 ∉ divValues u v (x+j*(u+v)) := by
    have := Nat.mul_le_mul_right (u+v) hj
    apply clear
    · unfold x;omega
    · omega
    rw [endpt,drop_add (Nat.dvd_mul_left_of_dvd dv j),drop_add (Nat.dvd_mul_left_of_dvd dv c)]
  rw [endpt]
  apply Classical.byContradiction
  intro win
  have bad := track_bound s.pos s.lt s.bound (by unfold x;omega) clean win
  have := Nat.le_mul_of_pos_right c (Nat.add_pos_left s.pos v)
  have := s.lt
  omega

theorem four (even : 2 ∣ h) : 4*A ∣ u+v := by
  obtain ⟨k,e⟩ := even
  refine ⟨k,?_⟩
  rw [s.sum,e, Nat.mul_left_comm (2*A) 2,← Nat.mul_assoc 2 (2*A)]
  rw [← Nat.mul_assoc]

private theorem odd_win (odd : r%2 = 1)
    (block : ∀ j, b ≤ j → j ≤ b+L → j%(2*A) = r%(2*A) → value u v j = 0)
    (lo : 3*b+4*u+delay u v c ≤ m) (hi : m ≤ 3*b+L)
    (phase : m%(2*A) = (3*r)%(2*A)) : value u v m ≠ 0 := by
  have win : value u v (m-u) = 0 := by
    apply s.force s.divides (b := 3*b+3*u) (by omega)
    intro j jl jr eq gate
    have row : (j+u)%(2*A) = (3*r)%(2*A) := by
      rw [Nat.add_mod_eq_add_mod_right _ eq, Nat.sub_add_cancel (by omega : u ≤ m),phase]
    rcases gate_cases gate with ⟨two,_⟩ | ⟨three,z⟩
    · have := mod_small (Nat.dvd_mul_right 2 A) row
      have := s.eu
      omega
    have same : (j/3-u)%(2*A) = r%(2*A) := by
      apply cancel_mul (s.three s.divides)
      have du : 2*A ∣ 4*u := Nat.mul_dvd_mul (by decide : 2 ∣ 4) s.au
      rw [← drop_add du,show 3*(j/3-u)+4*u = j+u by omega,row]
    have loss := block _ (by omega) (by omega) same
    exact add_u_ne s.pos loss (by rwa [Nat.sub_add_cancel (by omega : u ≤ j/3)])
  simpa [Nat.sub_add_cancel (by omega : u ≤ m)] using add_u_ne s.pos win

private theorem clear_even (odd : r%2 = 1)
    (block : ∀ j, b ≤ j → j ≤ b+L → j%(2*A) = r%(2*A) → value u v j = 0)
    (lo : 2*(3*b+4*u+delay u v c) ≤ n) (hi : n ≤ 2*(3*b+L))
    (phase : n%(4*A) = (6*r)%(4*A)) : 0 ∉ divValues u v n := by
  have par := mod_small (show 2 ∣ 4*A from Nat.dvd_mul_right_of_dvd (by decide) A) phase
  have half : (n/2)%(2*A) = (3*r)%(2*A) := by
    rw [show n=2*(n/2) by omega,show 4*A=2*(2*A) by omega,show 6*r=2*(3*r) by omega,
      Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at phase
    omega
  intro gate
  rcases gate_cases gate with ⟨_,z⟩ | ⟨three,z⟩
  · exact s.odd_win odd block (by omega) (by omega) half z
  have same : (n/6)%(2*A) = r%(2*A) := by
    apply cancel_mul (s.three s.divides)
    rw [show 3*(n/6)=n/2 by omega,half]
  have pos := s.pos
  have loss := block _ (by omega) (by omega) same
  rw [show n/3 = 2*(n/6) by omega] at z
  exact quotient_ne (.inl rfl) (by omega) z loss

/-- The phase in the original odd lane remains available for choosing
the lane in which its even descendants have to land. -/
theorem zones (even : 2 ∣ h) (odd : r%2 = 1) (L : Nat) :
    Near (fun a => ∃ t, t%A = r%A ∧ Zone u v A t a L) := by
  let D := 8*u+3*delay u v c
  apply (s.blocks (L+D) odd).scale (D := D) (by decide : 0 < 6)
  rintro b ⟨e,block⟩
  refine ⟨6*b+D,by omega,by omega,b,e,?_⟩
  intro n lo hi row
  apply s.force (s.four even) (b := 2*(3*b+4*u+delay u v c)) (by unfold D at lo;omega)
  intro j jl jr eq
  exact s.clear_even ((mod_small s.even e).trans odd) block jl (by omega) (eq.trans row)

end Setup
end IMark.Long.EvenAligned
