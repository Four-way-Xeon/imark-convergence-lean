import IMark.Research.Tracks
import IMark.Research.Scaling

/-!
# A sharp two-history formula for subtractions 2u and 3u

At a multiple of six the true outcomes choose one of five rules:
a forced win, a forced loss, a copy, or one of two disjunctions.
At most two earlier predicted outcomes are needed in any branch.
-/

namespace IMark.Long.SixStep23

open Tracks

variable {u t m a : Nat} {f : Nat → Nat}

abbrev Z (u n : Nat) := value (2*u) (3*u) n = 0

private theorem unit_info (hu : Nat.gcd u 6=1) : 0 < u ∧ ¬2 ∣ u ∧ ¬3 ∣ u := by
  have d : ¬2 ∣ u := by
    intro h
    have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
    rw [hu] at this
    omega
  have e : ¬3 ∣ u := by
    intro h
    have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
    rw [hu] at this
    omega
  exact ⟨by omega,d,e⟩

private theorem half (hm : 0 < m) (d : 2 ∣ m) (z : Z u (m/2)) : 0 ∈ divValues (2*u) (3*u) m :=
  List.mem_map.mpr ⟨m/2,mem_divisions.mpr ⟨2,by decide,by decide,hm,d,rfl⟩,z⟩

private theorem free (ht : 0 < t) : 0 ∉ divValues (2*u) (3*u) (6*t) ↔ ¬ Z u (3*t) ∧ ¬ Z u (2*t) := by
  constructor
  · intro h
    constructor
    · intro z
      apply h
      exact half (by omega) (by omega) (by rwa [show 6*t/2=3*t by omega])
    · intro z
      apply h
      exact List.mem_map.mpr ⟨2*t,mem_divisions.mpr
        ⟨3,by decide,by decide,by omega,by omega,by omega⟩,z⟩
  · rintro ⟨b,c⟩ h
    rcases gate_cases h with ⟨_,e⟩ | ⟨_,e⟩
    · apply b
      rwa [show 3*t=6*t/2 by omega]
    · apply c
      rwa [show 2*t=6*t/3 by omega]

private theorem right (hu : Nat.gcd u 6=1) (hf : Follows (2*u) (3*u) a f)
    (ht : a+6*u ≤ 6*t) :
    f (6*t-2*u) ≠ 0 ↔ f (6*t-5*u)=0 ∨ f (6*t-4*u)=0 ∨ Z u (3*t-u) := by
  obtain ⟨pos,odd,mod⟩ := unit_info hu
  rw [Ne,zero_iff hf (by omega),show 6*t-2*u-3*u=6*t-5*u by omega,
    show 6*t-2*u-2*u=6*t-4*u by omega]
  have gate : 0 ∈ divValues (2*u) (3*u) (6*t-2*u) ↔ Z u (3*t-u) := by
    constructor
    · intro g
      rcases gate_cases g with ⟨_,z⟩|⟨d,_⟩
      · rwa [show 3*t-u=(6*t-2*u)/2 by omega]
      · omega
    · intro z
      apply half (by omega) (by omega)
      rwa [show (6*t-2*u)/2=3*t-u by omega]
  grind

private theorem left (hu : Nat.gcd u 6=1) (hf : Follows (2*u) (3*u) a f)
    (ht : a+6*u ≤ 6*t) :
    f (6*t-3*u) ≠ 0 ↔ f (6*t-6*u)=0 ∨ f (6*t-5*u)=0 ∨ Z u (2*t-u) := by
  obtain ⟨pos,odd,mod⟩ := unit_info hu
  rw [Ne,zero_iff hf (by omega),show 6*t-3*u-3*u=6*t-6*u by omega,
    show 6*t-3*u-2*u=6*t-5*u by omega]
  have gate : 0 ∈ divValues (2*u) (3*u) (6*t-3*u) ↔ Z u (2*t-u) := by
    constructor
    · intro g
      rcases gate_cases g with ⟨d,_⟩|⟨_,z⟩
      · omega
      · rwa [show 2*t-u=(6*t-3*u)/3 by omega]
    · intro z
      exact List.mem_map.mpr ⟨2*t-u,mem_divisions.mpr
        ⟨3,by decide,by decide,by omega,by omega,by omega⟩,z⟩
  grind

def condition (u : Nat) (f : Nat → Nat) (t : Nat) : Prop :=
  ¬ Z u (3*t) ∧ ¬ Z u (2*t) ∧
    (f (6*t-5*u)=0 ∨ (Z u (3*t-u) ∧ Z u (2*t-u)) ∨
        (Z u (3*t-u) ∧ f (6*t-6*u)=0) ∨ (Z u (2*t-u) ∧ f (6*t-4*u)=0))

theorem prediction (hu : Nat.gcd u 6=1) (hf : Follows (2*u) (3*u) a f)
    (ht : a+7*u ≤ 6*t) : f (6*t)=0 ↔ condition u f t := by
  have pos := (unit_info hu).1
  have clash : f (6*t-4*u)=0 → f (6*t-6*u) ≠ 0 := by
    intro z
    rw [show 6*t-6*u=6*t-4*u-2*u by omega]
    exact ((zero_iff hf (by omega)).mp z).2.1
  rw [zero_iff hf (by omega),left hu hf (by omega),right hu hf (by omega),
    free (by omega),condition]
  grind

/-- The two supplementary true outcomes select which history,
if any, is read when both direct divisions are winning. -/
theorem branches (hu : Nat.gcd u 6=1) (hf : Follows (2*u) (3*u) a f)
    (ht : a+7*u ≤ 6*t) (p : ¬ Z u (3*t)) (q : ¬ Z u (2*t)) :
    (¬ Z u (3*t-u) → ¬ Z u (2*t-u) → (f (6*t)=0 ↔ f (6*t-5*u)=0)) ∧
    (Z u (3*t-u) → Z u (2*t-u) → f (6*t)=0) ∧
    (Z u (3*t-u) → ¬ Z u (2*t-u) → (f (6*t)=0 ↔ f (6*t-5*u)=0 ∨ f (6*t-6*u)=0)) ∧
    (¬ Z u (3*t-u) → Z u (2*t-u) → (f (6*t)=0 ↔ f (6*t-5*u)=0 ∨ f (6*t-4*u)=0)) := by
  have h := prediction hu hf ht
  unfold condition at h
  grind

theorem actual (ht : 0 < t) : Z 1 (6*t) ↔ condition 1 (value 2 3) t := by
  by_cases high : 0+7 ≤ 6*t
  · exact prediction (u := 1) (by decide) (real_follows (by decide) (by decide) 0) high
  have : t=1 := by omega
  subst t
  unfold condition Z
  decide +kernel

private def trial (u m : Nat) : Nat :=
  if 0 < u ∧ 23*u+1+3*u ≤ m then
    mex (trial u (m-3*u) :: trial u (m-2*u) :: divValues (2*u) (3*u) m)
  else if m=25*u then 1 else 0
termination_by m
decreasing_by all_goals omega

private theorem legal (pos : 0 < u) : Legal (2*u) (3*u) (23*u+1) (trial u) := by
  constructor
  · intro m h
    rw [trial,ite_eq_left ⟨pos,h⟩]
  · intro m l h
    rw [trial,ite_eq_right (by omega)]
    simp only [moves,ite_eq_left (by omega : 0 < 3*u ∧ 3*u ≤ m),List.length_cons]
    split <;> omega

private theorem sample (hu : Nat.gcd u 6=1) (i : Nat) : Z u (i*u) ↔ Z 1 i := by
  have h := Scaling.value_scale hu 2 3 i
  rw [Nat.mul_comm u 2,Nat.mul_comm u 3,Nat.mul_comm u i] at h
  unfold Z
  rw [h]

/-- A single nonzero guess at 25*u, with all other initial guesses zero,
violates the two-history formula at offset 7*u-1. -/
theorem witness (hu : Nat.gcd u 6=1) :
    ∃ f, Legal (2*u) (3*u) (23*u+1) f ∧
      (∀ i, 23*u+1 ≤ i → i < 26*u+1 → f i = if i=25*u then 1 else 0) ∧
      f (6*(5*u))=0 ∧ ¬condition u f (5*u) := by
  have pos := (unit_info hu).1
  have h := legal pos
  have f := h.1
  have on : ¬ Z u (15*u) ∧ ¬ Z u (10*u) ∧ ¬ Z u (14*u) ∧ ¬ Z u (9*u) := by
    rw [sample hu,sample hu,sample hu,sample hu]
    decide +kernel
  obtain ⟨a,b,c,d⟩ := on
  refine ⟨trial u,h,?_,?_,?_⟩
  · intro i l r
    rw [trial,ite_eq_right (by omega)]
  · apply (zero_iff f (by omega)).mpr
    refine ⟨?_,?_,?_⟩
    · intro z
      apply ((zero_iff f (by omega)).mp z).1
      rw [trial,ite_eq_right (by omega),ite_eq_right (by omega)]
    · intro z
      apply ((zero_iff f (by omega)).mp z).2.1
      rw [trial,ite_eq_right (by omega),ite_eq_right (by omega)]
    · apply (free (by omega)).mpr
      rw [show 3*(5*u)=15*u by omega,show 2*(5*u)=10*u by omega]
      exact ⟨a,b⟩
  · intro o
    have e := o.2.2
    rw [show 6*(5*u)-5*u=25*u by omega,show 3*(5*u)-u=14*u by omega,
      show 2*(5*u)-u=9*u by omega] at e
    have z : trial u (25*u)=1 := by rw [trial,ite_eq_right (by omega),ite_eq_left rfl]
    grind

theorem least (hu : Nat.gcd u 6=1) (d : Nat) :
    (∀ a f, Legal (2*u) (3*u) a f → ∀ t, a+d ≤ 6*t → (f (6*t)=0 ↔ condition u f t)) ↔
    7*u ≤ d := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro low
    obtain ⟨f,l,_,p,q⟩ := witness hu
    exact q ((h _ f l (5*u) (by omega)).mp p)
  · intro hd a f l t big
    exact prediction hu l.1 (by omega)

end IMark.Long.SixStep23
