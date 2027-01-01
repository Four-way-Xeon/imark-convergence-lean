import IMark.Research.ComplexityDriverPhases
import IMark.Research.ComplexityDriverProof
import IMark.Research.RayPointwise

/-!
# Permanent erroneous residues for the two pairs of sum five

The residue obstructions of ResidueFamily are strengthened here to
failure of pointwise convergence. A single fixed initialization
pattern works at every sufficiently late start. The sets of divisors
need not be singletons.
-/

namespace IMark.Driven.Fifth

open IMark.Residue

variable {R : Rules} {p r a m u v : Nat} {D : List Nat}

/-- A class where the true value and every division input are nonzero. -/
def OpenClass (R : Rules) (p r : Nat) :=
  ∃ A, ∀ n, A ≤ n → n%p=r → R.value n ≠ 0 ∧ 0 ∉ R.inputs n

theorem protected_errors (sym : R.Symmetric p) (openClass : OpenClass R p r) :
    ∃ A, ∀ a, A ≤ a → R.Legal a (R.phase p r a) ∧
      ∀ n, a ≤ n → n%p=r → R.phase p r a n=0 ∧ R.value n ≠ 0 := by
  obtain ⟨A,op⟩ := openClass
  refine ⟨max A R.w,?_⟩
  intro a large
  have free : R.Free p r a := fun n le eq => (op n (by omega) eq).2
  exact ⟨R.phase_legal _ _ (by omega),
    fun n le eq => ⟨R.phase_zero sym free le eq,(op n (by omega) eq).1⟩⟩

theorem permanent (sym : R.Symmetric p) (openClass : OpenClass R p r) (small : r < p) :
    ¬R.Pointwise := by
  intro pointwise
  obtain ⟨a,h⟩ := protected_errors sym openClass
  obtain ⟨legal,wrong⟩ := h a (Nat.le_refl _)
  obtain ⟨b,same⟩ := pointwise _ _ _ legal (R.true_legal a)
  let n := r+p*(a+b)
  have high : a+b ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
    (Nat.le_add_left _ _)
  obtain ⟨z,live⟩ := wrong n (by omega) (by unfold n;rw [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt small])
  exact live ((same _ (by omega)).symm.trans z)

variable (hu : 0 < u) (hv : u < v) (ok : ∀ d ∈ D, 1 < d)

theorem symmetric (pair : Five u v) : (Rules.pair hu hv D ok).Symmetric 5 := by
  have sum : u+v=5 := by unfold Five at pair;omega
  intro s mem
  change s ∈ [v,u] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨by omega,u,by change u ∈ [s,u];simp,by omega⟩
  exact ⟨by omega,v,by change v ∈ [v,s];simp,by omega⟩

private theorem unblocked (nonempty : D ≠ []) (M : Nat)
    (late : ∀ n, M ≤ n → n%5=r → Residue.value u v D n ≠ 0)
    (inputs : ∀ e ∈ D, ∀ q, M ≤ q → (e*q)%5=r → Residue.value u v D q ≠ 0) :
    OpenClass (Rules.pair hu hv D ok) 5 r := by
  refine ⟨M*D.max nonempty+M,?_⟩
  intro n big rem
  rw [Rules.value_pair,Rules.inputs_pair]
  refine ⟨late n (by omega) rem,?_⟩
  intro hit
  obtain ⟨q,mem,z⟩ := List.mem_map.mp hit
  obtain ⟨e,em,_,_,dvd,qEq⟩ := mem_divisions.mp mem
  have ep := ok e em
  apply inputs e em q _ _ z
  · rw [← qEq,Nat.le_div_iff_mul_le (by omega)]
    exact Nat.le_trans (Nat.mul_le_mul_left M (List.le_max_of_mem em)) (by omega)
  rw [← qEq,Nat.mul_div_cancel' dvd,rem]

/-- Divisors may freely mix the residues 0 and 2. -/
theorem open02 (pair : Five u v) (nonempty : D ≠ [])
    (ds : ∀ d ∈ D, d%5=0 ∨ d%5=2) :
    OpenClass (Rules.pair hu hv D ok) 5 (2*u-1) := by
  let Z (x : Nat) := x=0 ∨ x%5=3-u
  let N (x : Nat) := x%5=2*u-1 ∨ x%5=u+2
  have sub : SubPattern u v 0 Z N := by
    intro m
    unfold Z N
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have mult (d : Nat) (mem : d ∈ D) (x : Nat) :
      (d*x)%5=0 ∨ (d*x)%5=(2*x)%5 := by
    rw [← Nat.mod_mul_mod d x 5]
    rcases ds _ mem with h|h <;> simp [h]
  unfold Five at pair
  have en (d : Nat) (mem : d ∈ D) (x : Nat) (pos : 0 < x) (z : Z (d*x)) : N x := by
    have := mult d mem x
    have := Nat.mul_pos (Nat.lt_trans (by decide : 0 < 1) (ok d mem)) pos
    unfold N Z at *
    omega
  have trueN := certify_steps hu hv (by intro bad;unfold N at bad;omega) sub en
  apply unblocked hu hv ok nonempty 0
  · exact fun n _ eq => (trueN n).2 (.inl eq)
  intro d mem x _ eq
  apply (trueN x).2
  have := mult d mem x
  unfold N
  omega

/-- Divisors in either residue 3 or residue 4 considered separately.
Class zero stays nonzero after the first exceptional heap. -/
private theorem open0 (nonempty : D ≠ []) (M : Nat)
    (ds : ∀ d ∈ D, d%5=3 ∨ d%5=4)
    (late : ∀ n, M ≤ n → n%5=0 → Residue.value u v D n ≠ 0) :
    OpenClass (Rules.pair hu hv D ok) 5 0 := by
  apply unblocked hu hv ok nonempty M late
  intro e mem n large hit
  apply late n large
  rw [← Nat.mod_mul_mod e n 5] at hit
  rcases ds _ mem with h|h <;> rw [h] at hit <;> omega

theorem open3 (pair : Five u v) (nonempty : D ≠ []) (ds : ∀ d ∈ D, d%5=3) :
    OpenClass (Rules.pair hu hv D ok) 5 0 := by
  let δ := D.min nonempty
  let M := 5*δ
  have low : 5 < M := by
    have big : 1 < δ := ok _ (List.min_mem nonempty)
    unfold M;omega
  have modM : M%5=0 := Nat.mul_mod_right _ _
  let r := 3-u
  let Z (n : Nat) := (n<M ∧ n%5=0) ∨ (n≤M+r ∧ n%5=r) ∨ (M≤n ∧ n%5=2*r)
  let N (n : Nat) := n%5=u+2 ∨ (n<M+2*r ∧ n%5=2*u-1) ∨
    (n<M ∧ n%5=2*r) ∨ (M≤n ∧ n%5=0)
  have sub : SubPattern u v M Z N := by
    intro x
    unfold Z N r
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> intro h <;> omega
  have quot (e : Nat) (mem : e ∈ D) (q : Nat) (pos : 0 < q) (z : Z (e*q)) : N q := by
    have rem : (e*q)%5=(3*q)%5 := by rw [← Nat.mod_mul_mod e q 5,ds _ mem]
    have lt : e*q<M → q<5 := by
      intro small
      apply Nat.lt_of_mul_lt_mul_left (a := e)
      exact Nat.lt_of_lt_of_le small (by
        rw [Nat.mul_comm e]
        exact Nat.mul_le_mul_left _ (List.min_le_of_mem mem))
    have bound : 2*q ≤ e*q := Nat.mul_le_mul_right q (ok _ mem)
    unfold Five at pair
    unfold Z at z
    unfold N
    unfold r at *
    omega
  have good := certify_pattern hu hv (show 5=u+v by unfold Five at pair;omega)
    (List.min_mem nonempty) (ok _ (List.min_mem nonempty)) rfl (show Z 5 from .inl ⟨low,rfl⟩)
    sub quot
  apply open0 hu hv ok nonempty M (fun e h => .inl (ds _ h))
  exact fun n h r => (good n).2 (.inr (.inr (.inr ⟨h,r⟩)))

theorem open4 (pair : Five u v) (nonempty : D ≠ []) (ds : ∀ d ∈ D, d%5=4) :
    OpenClass (Rules.pair hu hv D ok) 5 0 := by
  have reflectedD : ∀ d ∈ D, 1 < d ∧ 5 ∣ d+1 := by
    intro d mem
    exact ⟨ok _ mem,by have := ds _ mem;omega⟩
  apply open0 hu hv ok nonempty (5*D.min nonempty) (fun e h => .inr (ds _ h))
  intro n high rem z
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := ((reflected_evens (v := 4) (by decide) (by decide) nonempty reflectedD).1 n).mp z
    change evens 4 5 (5*D.min nonempty) n at h
    unfold evens phases at h;omega
  have h := ((reflected_band (u := 2) (v := 3) (by decide) (by decide) (by decide)
    nonempty reflectedD).1 n).mp z
  change band 2 5 (5*D.min nonempty) n at h
  unfold band phases at h;omega

end IMark.Driven.Fifth
