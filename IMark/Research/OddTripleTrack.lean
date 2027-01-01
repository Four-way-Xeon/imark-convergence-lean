import IMark.Research.Tracks

/-!
# Permanent outcome progressions at odd sums divisible by three

Let w=u+v be odd, divisible by three, with u not a multiple of
three. Consider the two starts 2u and v-u, opposite modulo w.
A short initial interval of zeros on either progression is enough
to propagate forever. On one of them the initial heap itself always
supplies the needed zero, except in the ratio-two case.
-/

namespace IMark.Long.OddTripleTrack

open Tracks

variable {u v a j n : Nat}

private theorem parity (h : (u+v)%2 = 1) (j : Nat) :
    j*(u+v)%2 = j%2 := by rw [Nat.mul_mod,h,Nat.mul_one,Nat.mod_mod]

private theorem no_third (hs : 3 ∣ u+v) (hu : ¬ 3 ∣ u) (hv : u < v) (j : Nat) :
    ¬ 3 ∣ 2*u+j*(u+v) ∧ ¬ 3 ∣ v-u+j*(u+v) := by
  have : 3 ∣ j*(u+v) := Nat.dvd_mul_left_of_dvd hs j
  omega

/-- On the 2u progression the half of term 2i is exactly u below
term i. The third is never legal. -/
theorem positive (hu : 0 < u) (hv : u < v) (odd : (u+v)%2 = 1)
    (hs : 3 ∣ u+v) (unit : ¬ 3 ∣ u)
    (seed : ∀ i, a ≤ i → i ≤ 2*a → value u v (2*u+i*(u+v)) = 0)
    (hj : a ≤ j) : value u v (2*u+j*(u+v)) = 0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j ≤ 2*a
    · exact seed j hj h
    have prev := ih (j-1) (by omega) (by omega)
    have e : 2*u+(j-1)*(u+v)+(u+v) = 2*u+j*(u+v) := by
      rw [Nat.add_assoc,← Nat.succ_mul,show (j-1).succ = j by omega]
    have step := (real_step hu hv prev).2.2
    rw [e] at step
    apply step.mpr
    intro g
    rcases gate_cases g with ⟨d,z⟩|⟨d,_⟩
    · have := parity odd j
      have s : 2*(j/2) = j := by omega
      have dbl : j*(u+v) = 2*(j/2*(u+v)) := by rw [← Nat.mul_assoc,s]
      have hit := ih (j/2) (by omega) (by omega)
      have q := sub_u_ne hu (by omega) hit
      rw [show (2*u+j*(u+v))/2 = 2*u+j/2*(u+v)-u by omega] at z
      exact q z
    exact (no_third hs unit hv j).1 d

/-- On the v-u progression the half of term 2i+1 is u above term i. -/
theorem negative (hu : 0 < u) (hv : u < v) (odd : (u+v)%2 = 1)
    (hs : 3 ∣ u+v) (unit : ¬ 3 ∣ u)
    (seed : ∀ i, a ≤ i → i ≤ 2*a → value u v (v-u+i*(u+v)) = 0)
    (hj : a ≤ j) : value u v (v-u+j*(u+v)) = 0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j ≤ 2*a
    · exact seed j hj h
    have prev := ih (j-1) (by omega) (by omega)
    have e : v-u+(j-1)*(u+v)+(u+v) = v-u+j*(u+v) := by
      rw [Nat.add_assoc,← Nat.succ_mul,show (j-1).succ = j by omega]
    have step := (real_step hu hv prev).2.2
    rw [e] at step
    apply step.mpr
    intro g
    rcases gate_cases g with ⟨d,z⟩|⟨d,_⟩
    · have := parity odd j
      have s : (2*(j/2)).succ = j := by omega
      have dbl : j*(u+v) = 2*(j/2*(u+v))+(u+v) := by
        rw [← Nat.mul_assoc,← Nat.succ_mul,s]
      have hit := ih (j/2) (by omega) (by omega)
      rw [show (v-u+j*(u+v))/2 = v-u+j/2*(u+v)+u by omega] at z
      exact add_u_ne hu hit z
    exact (no_third hs unit hv j).2 d

private theorem origin : value u v 0 = 0 := by
  rw [value_eq]
  have hn (a : Nat) : ¬ (0 < a ∧ a = 0) := by omega
  simp [moves,IMark.moves,divisions,mex_eq_zero_iff,hn]

theorem left (hu : 0 < u) (far : 2*u < v) (odd : (u+v)%2 = 1)
    (hs : 3 ∣ u+v) (unit : ¬ 3 ∣ u) (j : Nat) :
    value u v (2*u+j*(u+v)) = 0 := by
  apply positive hu (by omega) odd hs unit (a := 0) _ (Nat.zero_le _)
  intro i _ hi
  rw [show i = 0 by omega,Nat.zero_mul,Nat.add_zero,value_eq,mex_eq_zero_iff]
  have win : value u v u ≠ 0 := by simpa using add_u_ne hu (origin (u := u) (v := v))
  have free : 0 ∉ divValues u v (2*u) := by
    intro g
    rcases gate_cases g with ⟨_,z⟩|⟨_,_⟩
    · exact win (by rwa [show 2*u/2 = u by omega] at z)
    omega
  unfold divValues at free
  simp [moves,IMark.moves,hu,show u ≤ 2*u by omega,show ¬2*u ≥ v by omega,
    show 2*u-u = u by omega,Ne.symm win,free]

theorem right (hu : 0 < u) (hv : u < v) (near : v < 2*u) (odd : (u+v)%2 = 1)
    (hs : 3 ∣ u+v) (unit : ¬ 3 ∣ u) (j : Nat) :
    value u v (v-u+j*(u+v)) = 0 := by
  apply negative hu hv odd hs unit (a := 0) _ (Nat.zero_le _)
  intro i _ hi
  rw [show i = 0 by omega,Nat.zero_mul,Nat.add_zero,value_eq,mex_eq_zero_iff]
  have free : 0 ∉ divValues u v (v-u) := by
    intro g
    have := gate_dvd g
    omega
  unfold divValues at free
  simp [moves,IMark.moves,show ¬ u ≤ v-u by omega,show ¬ v ≤ v-u by omega,free]

def base (u v : Nat) := if 2*u < v then 2*u else v-u

/-- Explicit permanent labels. No convergence hypothesis is used. -/
theorem labels (hu : 0 < u) (hv : u < v) (ne : 2*u ≠ v) (odd : (u+v)%2 = 1)
    (hs : 3 ∣ u+v) (unit : ¬ 3 ∣ u) (j : Nat) :
    let m := base u v+j*(u+v)
    value u v m = 0 ∧ value u v (m+u) ≠ 0 ∧ value u v (m+v) ≠ 0 ∧
    0 ∉ divValues u v (m+(u+v)) := by
  have hit (i : Nat) : value u v (base u v+i*(u+v)) = 0 := by
    unfold base
    split
    · exact left hu (by omega) odd hs unit i
    exact right hu hv (by omega) odd hs unit i
  obtain ⟨a,b,h⟩ := real_step hu hv (hit j)
  exact ⟨hit j,a,b,h.mp (by rw [Nat.add_assoc,← Nat.succ_mul]; exact hit _)⟩

end IMark.Long.OddTripleTrack
