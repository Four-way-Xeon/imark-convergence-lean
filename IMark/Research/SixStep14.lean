import IMark.Research.Tracks
import IMark.Research.Scaling

/-!
# A sharp five-input formula for subtractions u and 4u

Suppose u is coprime to six. At multiples of six, a restart reads two
earlier predicted outcomes and three true outcomes at smaller quotients.
The exact common threshold 13*u is measured from the first guess.
-/

namespace IMark.Long.SixStep14

open Tracks

variable {u t m a : Nat} {f : Nat → Nat}

abbrev Z (u n : Nat) := value u (4*u) n = 0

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

private theorem divided (hf : Follows u (4*u) a f) (hm : a+4*u ≤ m) (off : f m ≠ 0)
    (l : f (m-4*u) ≠ 0) (r : f (m-u) ≠ 0) :
    (2 ∣ m ∧ Z u (m/2)) ∨ (3 ∣ m ∧ Z u (m/3)) := by
  apply gate_cases
  exact Classical.byContradiction fun h => off ((zero_iff hf hm).mpr ⟨l,r,h⟩)

private theorem half (hm : 0 < m) (d : 2 ∣ m) (z : Z u (m/2)) : 0 ∈ divValues u (4*u) m :=
  List.mem_map.mpr ⟨m/2,mem_divisions.mpr ⟨2,by decide,by decide,hm,d,rfl⟩,z⟩

private theorem free (ht : 0 < t) : 0 ∉ divValues u (4*u) (6*t) ↔ ¬ Z u (3*t) ∧ ¬ Z u (2*t) := by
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

/-- Once the previous position on the five-step track is winning, the
two subtraction followers can both win only with this pair of losses. -/
theorem source (hu : Nat.gcd u 6=1) (hf : Follows u (4*u) a f) (ht : a+13*u ≤ 6*t)
    (p : f (6*t-5*u) ≠ 0) (l : f (6*t-4*u) ≠ 0) (r : f (6*t-u) ≠ 0) :
    Z u (3*t-2*u) ∧ f (6*t-7*u) = 0 := by
  obtain ⟨pos,odd,mod⟩ := unit_info hu
  have two : f (6*t-2*u) = 0 := by
    apply Classical.byContradiction
    intro no
    rcases divided hf (by omega) r
      (by rwa [show 6*t-u-4*u=6*t-5*u by omega]) (by rwa [show 6*t-u-u=6*t-2*u by omega])
      with ⟨d,_⟩|⟨d,_⟩ <;> omega
  have q := (zero_iff hf (by omega)).mp two
  have six : f (6*t-6*u) ≠ 0 := by
    rw [show 6*t-6*u=6*t-2*u-4*u by omega]
    exact q.1
  have nine : f (6*t-9*u) = 0 := by
    apply Classical.byContradiction
    intro no
    rcases divided hf (by omega) p
      (by rwa [show 6*t-5*u-4*u=6*t-9*u by omega]) (by rwa [show 6*t-5*u-u=6*t-6*u by omega])
      with ⟨d,_⟩|⟨d,_⟩ <;> omega
  have eight : f (6*t-8*u) ≠ 0 := by
    intro z
    apply ((zero_iff hf (by omega)).mp z).2.1
    rwa [show 6*t-8*u-u=6*t-9*u by omega]
  have mark : Z u (3*t-2*u) := by
    rcases divided hf (by omega) l
      (by rwa [show 6*t-4*u-4*u=6*t-8*u by omega]) (by rwa [show 6*t-4*u-u=6*t-5*u by omega])
      with ⟨_,z⟩|⟨d,_⟩
    · rwa [show 3*t-2*u=(6*t-4*u)/2 by omega]
    · omega
  refine ⟨mark,?_⟩
  apply Classical.byContradiction
  intro no
  have early : Z u ((6*t-6*u)/3) := by
    rcases divided hf (by omega) six
      (by rw [show 6*t-6*u-4*u=6*t-9*u-u by omega]; exact ((zero_iff hf (by omega)).mp nine).2.1)
      (by rwa [show 6*t-6*u-u=6*t-7*u by omega]) with ⟨_,e⟩|⟨_,e⟩
    · apply False.elim
      apply add_u_ne pos e
      rwa [show (6*t-6*u)/2+u=3*t-2*u by omega]
    · exact e
  have three : f (6*t-3*u) ≠ 0 := by
    rw [show 6*t-3*u=6*t-2*u-u by omega]
    exact q.2.1
  rcases divided hf (by omega) three (by rwa [show 6*t-3*u-4*u=6*t-7*u by omega])
    (by rwa [show 6*t-3*u-u=6*t-4*u by omega]) with ⟨d,_⟩|⟨_,e⟩
  · omega
  · apply add_u_ne pos early
    rwa [show (6*t-6*u)/3+u=(6*t-3*u)/3 by omega]

private theorem emit (hu : Nat.gcd u 6=1) (hf : Follows u (4*u) a f) (ht : a+13*u ≤ 6*t)
    (p : Z u (3*t-2*u)) (q : f (6*t-7*u) = 0) :
    f (6*t-4*u) ≠ 0 ∧ f (6*t-u) ≠ 0 := by
  obtain ⟨pos,odd,mod⟩ := unit_info hu
  have two : f (6*t-2*u) = 0 := by
    have e := (step pos (by omega) hf (by omega) q).2.2
    rw [show 6*t-7*u+(u+4*u)=6*t-2*u by omega] at e
    apply e.mpr
    intro g
    rcases gate_cases g with ⟨_,z⟩|⟨d,_⟩
    · apply add_u_ne pos p
      rwa [show 3*t-2*u+u=(6*t-2*u)/2 by omega]
    · omega
  constructor
  · intro z
    apply ((zero_iff hf (by omega)).mp z).2.2
    apply half (by omega) (by omega)
    rwa [show (6*t-4*u)/2=3*t-2*u by omega]
  · intro z
    apply ((zero_iff hf (by omega)).mp z).2.1
    rwa [show 6*t-u-u=6*t-2*u by omega]

def condition (u : Nat) (f : Nat → Nat) (t : Nat) : Prop :=
  ¬ Z u (3*t) ∧ ¬ Z u (2*t) ∧ (f (6*t-5*u) = 0 ∨ Z u (3*t-2*u) ∧ f (6*t-7*u) = 0)

theorem prediction (hu : Nat.gcd u 6=1) (hf : Follows u (4*u) a f) (ht : a+13*u ≤ 6*t) :
    f (6*t) = 0 ↔ condition u f t := by
  have pos := (unit_info hu).1
  constructor
  · intro z
    obtain ⟨l,r,block⟩ := (zero_iff hf (by omega)).mp z
    obtain ⟨v,w⟩ := (free (u := u) (by omega)).mp block
    refine ⟨v,w,?_⟩
    by_cases p : f (6*t-5*u) = 0
    · exact .inl p
    · exact .inr (source hu hf ht p l r)
  · rintro ⟨v,w,q⟩
    have g := (free (u := u) (t := t) (by omega)).mpr ⟨v,w⟩
    rcases q with z|⟨z,b⟩
    · have e := (step pos (by omega) hf (by omega) z).2.2
      rw [show 6*t-5*u+(u+4*u)=6*t by omega] at e
      exact e.mpr g
    · obtain ⟨l,r⟩ := emit hu hf ht z b
      exact (zero_iff hf (by omega)).mpr ⟨l,r,g⟩

/-- For the actual first game the two small positive multiples of six
can be checked separately. The resulting formula holds for all t>0. -/
theorem actual (ht : 0 < t) :
    Z 1 (6*t) ↔ ¬ Z 1 (3*t) ∧ ¬ Z 1 (2*t) ∧
      (Z 1 (6*t-5) ∨ Z 1 (3*t-2) ∧ Z 1 (6*t-7)) := by
  by_cases high : 0+13 ≤ 6*t
  · exact prediction (u := 1) (by decide) (real_follows (by decide) (by decide) 0) high
  rcases (show t=1 ∨ t=2 by omega) with rfl|rfl <;> decide +kernel

private theorem zeros (hu : Nat.gcd u 6=1) (m : Nat) :
    guess u (4*u) (5*u+1) 0 (u*m) = guess 1 4 6 0 m := by
  have pos := (unit_info hu).1
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases high : 10 ≤ m
    · have h := Nat.mul_le_mul_left u high
      rw [Nat.mul_comm u 10] at h
      rw [guess,ite_eq_left (by omega)]
      conv => rhs; rw [guess,ite_eq_left (by omega)]
      have scale := Scaling.divValues_scale hu 1 4 m
      rw [Nat.mul_one,Nat.mul_comm u 4] at scale
      rw [scale,show u*m-4*u=u*(m-4) by rw [Nat.mul_sub_left_distrib,Nat.mul_comm u 4],
        show u*m-u=u*(m-1) by rw [Nat.mul_sub_left_distrib,Nat.mul_one],
        ih (m-4) (by omega),ih (m-1) (by omega)]
    · have h := Nat.mul_le_mul_left u (by omega : m ≤ 9)
      rw [Nat.mul_comm u 9] at h
      rw [guess,ite_eq_right (by omega)]
      conv => rhs; rw [guess,ite_eq_right (by omega)]

/-- The all-zero history beginning at 5*u+1 fails at 18*u, just
one position before the common threshold. -/
theorem witness (hu : Nat.gcd u 6=1) :
    ∃ f, Legal u (4*u) (5*u+1) f ∧ (∀ i, 5*u+1 ≤ i → i < 9*u+1 → f i=0) ∧
      f (13*u) ≠ 0 ∧ f (11*u) ≠ 0 ∧ f (18*u) = 0 := by
  have pos := (unit_info hu).1
  refine ⟨guess u (4*u) (5*u+1) 0,
    guess_legal pos (by omega) (by omega) (by decide),?_,?_⟩
  · intro i lo hi
    rw [guess,ite_eq_right (by omega)]
  · rw [Nat.mul_comm 13 u,Nat.mul_comm 11 u,Nat.mul_comm 18 u,
      zeros hu,zeros hu,zeros hu]
    decide +kernel

/-- The delay is optimal for this recurrence at multiples of six. -/
theorem least (hu : Nat.gcd u 6=1) (d : Nat) :
    (∀ a f, Legal u (4*u) a f → ∀ t, a+d ≤ 6*t → (f (6*t)=0 ↔ condition u f t)) ↔
    13*u ≤ d := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro low
    obtain ⟨f,l,_,p,q,z⟩ := witness hu
    have test := h (5*u+1) f l (3*u) (by omega)
    rw [show 6*(3*u)=18*u by omega] at test
    have e := (test.mp z).2.2
    rw [show 6*(3*u)-5*u=13*u by omega,show 6*(3*u)-7*u=11*u by omega] at e
    rcases e with a|⟨_,b⟩
    · exact p a
    · exact q b
  · intro hd a f l t big
    exact prediction hu l.1 (by omega)

end IMark.Long.SixStep14
