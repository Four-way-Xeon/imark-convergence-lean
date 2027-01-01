import IMark.Research.PulseEvenCatalog
import IMark.Research.SparseFrontier

/-!
# Permanent ternary rays after the last losing multiple of five

The propagation starts immediately after the cutoff, with no further
waiting period. Each losing heap x congruent to 9 modulo 10 gives a
ray of losses at 3^j*(x+1)-1. Distinct such heaps in (L,3L) name
distinct primitive labels in any catalogue for the actual game.
-/

namespace IMark.Long.Pulse.After

open Tracks
open SparseWaves.RayCode23

def Clear (L : Nat) := ∀ x, L < x → 5 ∣ x → value 2 3 x ≠ 0

def Hit (x : Nat) := 10 ∣ x+1 ∧ value 2 3 x = 0

def Label (x r : Nat) := ¬ 3 ∣ r ∧ ∃ j, x+1 = 3^j*(10*r)

variable {L x y r s : Nat} {S : Nat → Prop}

theorem clear_of_last (h : Sparse.LastFive 2 3 L) : Clear L := h.2.2

/-- At 3*x+3 the centre and its quotient options are nonzero.
The option 3*x is nonzero too. Thus 3*x+1 is losing, which
suppresses 3*x-1, leaving no blocker at 3*x+2. -/
theorem next (h : Clear L) (lo : L < x) (hx : Hit x) : Hit (3*x+2) := by
  obtain ⟨d,z⟩ := hx
  have large : value 2 3 (3*x) ≠ 0 :=
    fun a => quotient_ne (.inr rfl) (by omega) a z
  have mid : value 2 3 (3*x+1) = 0 := by
    apply Classical.byContradiction
    intro no
    have bad := gate_of_ne (by decide : 0 < 2) (by decide : 2 < 3)
      (by omega : 3 ≤ 3*x+3) (h _ (by omega) (by omega))
      (by rwa [show 3*x+3-3 = 3*x by omega])
      (by rwa [show 3*x+3-2 = 3*x+1 by omega])
    rcases gate_cases bad with ⟨_,hit⟩|⟨_,hit⟩ <;> exact h _ (by omega) (by omega) hit
  refine ⟨by omega,?_⟩
  apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3)
    (by omega : 3 ≤ 3*x+2)).mpr
  refine ⟨?_,?_,fun g => by have := gate_dvd g; omega⟩
  · rw [show 3*x+2-3 = 3*x+1-2 by omega]
    exact sub_u_ne (by decide) (by omega) mid
  rwa [show 3*x+2-2 = 3*x by omega]

theorem ray (h : Clear L) (lo : L < x) (hx : Hit x) (j : Nat) :
    Hit (3^j*(x+1)-1) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have a := Nat.le_mul_of_pos_left (x+1) (Nat.pow_pos (n := j) (by decide : 0 < 3))
    rw [Nat.pow_succ',Nat.mul_assoc,show 3*(3^j*(x+1))-1 = 3*(3^j*(x+1)-1)+2 by omega]
    exact next h (by omega) ih

private theorem strip {n : Nat} (pos : 0 < n) : ∃ r j, ¬ 3 ∣ r ∧ n = 3^j*r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases d : 3 ∣ n
    · obtain ⟨r,j,hr,eq⟩ := ih (n/3) (by omega) (by omega)
      refine ⟨r,j+1,hr,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← eq]
      omega
    exact ⟨n,0,d,by simp⟩

theorem Hit.label (hx : Hit x) : ∃ r, Label x r := by
  obtain ⟨q,e⟩ := hx.1
  obtain ⟨r,j,hr,rfl⟩ := strip (by omega : 0 < q)
  exact ⟨r,hr,j,by rw [e,Nat.mul_left_comm]⟩

theorem Label.member (p : Represents S (value 2 3)) (h : Clear L) (lo : L < x)
    (hx : Hit x) (lab : Label x r) : S r := by
  obtain ⟨⟨_,catalog⟩,a,model⟩ := p
  obtain ⟨prim,j,e⟩ := lab
  have late := (ray h lo hx (a+2)).2
  have up := Nat.le_mul_of_pos_right (3^(a+2)) (by omega : 0 < x+1)
  have := Nat.lt_pow_self (n := a+2) (a := 3) (by decide)
  have info := (model _ (by omega : a ≤ 3^(a+2)*(x+1)-1)).mp late
  rw [show 3^(a+2)*(x+1) = 3^(a+j)*(90*r) by
    rw [e,Nat.pow_add,Nat.pow_add,show 90 = 3^2*10 by decide]; ac_rfl] at info
  exact (catalog.read prim _).mp info

theorem Label.separate (a : Label x r) (b : Label y s) (lt : x < y)
    (near : y+1 < 3*(x+1)) : r ≠ s := by
  rintro rfl
  obtain ⟨i,e⟩ := a.2
  obtain ⟨j,f⟩ := b.2
  by_cases step : i < j
  · have p := Nat.mul_le_mul_right (10*r) (Nat.pow_le_pow_right (by decide : 0 < 3) step)
    rw [Nat.pow_succ',Nat.mul_assoc] at p
    omega
  have p := Nat.mul_le_mul_right (10*r) (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show j ≤ i by omega))
  omega

end IMark.Long.Pulse.After
