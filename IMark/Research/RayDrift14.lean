import IMark.Research.FirstWindow14

/-!
# A displaced odd source at the first central zero

When the half row satisfies FirstEvent14.Window, a central zero after
four nonzero centres forces both an event at half its index and an
odd event three block indices to the left. The latter propagates by
tripling as long as the corresponding half windows remain available.
-/

namespace IMark.Long.FirstEvent14.Drift

open Tracks

variable {k n x : Nat}

abbrev Z (x : Nat) := value 1 4 x = 0

private theorem denied (hn : 4 ≤ n) (f : ¬ Z n) (a : ¬ Z (n-4))
    (b : ¬ Z (n-1)) :
    (2 ∣ n ∧ Z (n/2)) ∨ (3 ∣ n ∧ Z (n/3)) :=
  gate_cases (gate_of_ne (by decide) (by decide) hn f a b)

private theorem half_off (h : Window k) (hk : 40 ≤ k)
    (r : Nat) (hr : r=6 ∨ r=16) (d : 2 ∣ 5*k-r) :
    ¬ Z ((5*k-r)/2) := by
  rw [show (5*k-r)/2=5*((5*k-r)/10)+2 by omega]
  exact h.mirror _ (by omega) (by omega)

/-- The two events lie at centres 5*(k/2) and 5*(k-3). -/
theorem pair (hk : 40 ≤ k) (h : Window k)
    (hp : ∀ j, 1 ≤ j → j ≤ 4 → ¬ Z (5*(k-j))) (z : Z (5*k)) :
    2 ∣ k ∧ 3 ∣ k ∧ Z (5*(k/2)-2) ∧ Z (5*(k-3)-2) := by
  obtain ⟨even,seed⟩ := first hk h hp z
  have d := h.triple (k/2) (by omega) (by omega) seed
  have prev (j : Nat) (hj : 1 ≤ j) (h4 : j ≤ 4) : ¬ Z (5*k-5*j) := by
    rw [← Nat.mul_sub]
    exact hp _ hj h4
  have a : Z (5*k-2) := by
    apply Classical.byContradiction
    intro no
    rcases denied (by omega) (sub_u_ne (by decide) (by omega) z)
      (by rw [show 5*k-1-4=5*k-5*1 by omega]; exact prev 1 (by decide) (by decide))
      (by rwa [show 5*k-1-1=5*k-2 by omega]) with ⟨u,_⟩ | ⟨u,_⟩ <;> omega
  have b : Z (5*k-7) := by
    apply Classical.byContradiction
    intro no
    have u : Z ((5*k-3)/3) := by
      have f : ¬ Z (5*k-3) := by
        rw [show 5*k-3=5*k-2-1 by omega]
        exact sub_u_ne (by decide) (by omega) a
      rcases denied (by omega) f (by rwa [show 5*k-3-4=5*k-7 by omega])
        (by rw [show 5*k-3-1=5*k-4 by omega]; exact sub_v_ne (by decide) (by omega) z)
        with ⟨e,_⟩ | ⟨_,e⟩
      · omega
      · exact e
    have f : ¬ Z (5*k-6) := by
      rw [show 5*k-6=5*k-2-4 by omega]
      exact sub_v_ne (by decide) (by omega) a
    rcases denied (by omega) f
      (by rw [show 5*k-6-4=5*k-5*2 by omega]; exact prev 2 (by decide) (by decide))
      (by rwa [show 5*k-6-1=5*k-7 by omega]) with ⟨e,q⟩ | ⟨_,q⟩
    · exact half_off h hk 6 (by decide) e q
    · apply add_u_ne (by decide) q
      rwa [show (5*k-6)/3+1=(5*k-3)/3 by omega]
  have c : Z (5*k-12) := by
    apply Classical.byContradiction
    intro no
    have f : ¬ Z (5*k-11) := by
      rw [show 5*k-11=5*k-7-4 by omega]
      exact sub_v_ne (by decide) (by omega) b
    rcases denied (by omega) f
      (by rw [show 5*k-11-4=5*k-5*3 by omega]; exact prev 3 (by decide) (by decide))
      (by rwa [show 5*k-11-1=5*k-12 by omega]) with ⟨u,_⟩ | ⟨u,_⟩ <;> omega
  refine ⟨by omega,by omega,seed,?_⟩
  apply Classical.byContradiction
  intro no
  have f : ¬ Z (5*k-16) := by
    rw [show 5*k-16=5*k-12-4 by omega]
    exact sub_v_ne (by decide) (by omega) c
  rcases denied (by omega) f
    (by rw [show 5*k-16-4=5*k-5*4 by omega]; exact prev 4 (by decide) (by decide))
    (by rwa [show 5*k-16-1=5*(k-3)-2 by omega]) with ⟨u,q⟩ | ⟨u,_⟩
  · exact half_off h hk 16 (by decide) u q
  · omega

/-- A left exception on an odd-indexed centre is copied to its triple
using only one positive half-scale observation. -/
theorem triple (hn : 10 ≤ n) (odd : ¬ 2 ∣ n) (z : Z (5*n-2))
    (h : Window (3*n)) : Z (5*(3*n)-2) := by
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · intro u
    apply quotient_ne (d := 3) (.inr rfl) (by omega) _ z
    rwa [show 3*(5*n-2)=5*(3*n)-2-4 by omega]
  · intro u
    have q := h.right ((3*n-1)/2) (by omega) (by omega) (by omega)
    apply quotient_ne (d := 2) (.inl rfl) (by omega) _ q
    rwa [show 2*(5*((3*n-1)/2)+1)=5*(3*n)-2-1 by omega]
  · intro g
    rcases gate_cases g with ⟨d,_⟩ | ⟨d,_⟩ <;> omega

end IMark.Long.FirstEvent14.Drift
