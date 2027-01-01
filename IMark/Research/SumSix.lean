import IMark.Research.Tracks

/-!
# Obstructions at sums divisible by six

If the sum is a multiple of six, a putative uniform bound forces
all sufficiently late numbers coprime to six to be losing. This
alone precludes two even steps. For two odd steps, it also controls
the even heaps and, in the split case modulo three, certain odd
multiples of three. A false zero track then rules out every sum
divisible by twelve and further sums divisible by eighteen.
-/

namespace IMark.Long.SumSix

open Tracks

variable {u v c n m : Nat}

def cutoff (u v c : Nat) := v+c*(u+v)

private theorem impossible (hu : 0 < u) (hv : u < v) (h : c*(u+v)+v ≤ c) : False := by
  have : c ≤ c*(u+v) := by
    simpa using Nat.mul_le_mul_left c (show 1 ≤ u+v by omega)
  omega

/-- All large odd nonmultiples of three are losing under a uniform bound. -/
theorem coprime_zero (hu : 0 < u) (hv : u < v) (hs : 6 ∣ u+v)
    (hc : PaperBound u v c) (hn : cutoff u v c ≤ n) (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) :
    value u v n = 0 := by
  unfold cutoff at hn
  let a := n-c*(u+v)
  have he : a+c*(u+v) = n := by unfold a; omega
  have hstep (j : Nat) : 6 ∣ j*(u+v) := Nat.dvd_mul_left_of_dvd hs j
  have h0 := hstep c
  apply Classical.byContradiction
  intro ne
  apply impossible hu hv
  apply track_bound hu hv hc (n := a) (by omega) _ (by rwa [he])
  intro j _ _ g
  have := hstep j
  have := gate_dvd g
  omega

theorem even_steps (hu : 0 < u) (hv : u < v) (hs : 6 ∣ u+v)
    (he : 2 ∣ u) (c : Nat) : ¬ PaperBound u v c := by
  intro hc
  let n := 6*cutoff u v c + if 3 ∣ 1+u then 5 else 1
  have h : cutoff u v c ≤ n ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 3 ∣ n+u := by
    unfold n; split <;> omega
  have z := coprime_zero hu hv hs hc h.1 h.2.1 h.2.2.1
  exact add_u_ne hu z (coprime_zero hu hv hs hc (by omega) (by omega) h.2.2.2)

/-- If the odd steps are nonmultiples of three, the conclusion holds
on all sufficiently late even heaps. Otherwise it holds away from
the multiples of three. -/
theorem even_ne (hu : 0 < u) (hv : u < v) (hs : 6 ∣ u+v) (odd : ¬ 2 ∣ u)
    (hc : PaperBound u v c) (hn : cutoff u v c + v ≤ n) (h₂ : 2 ∣ n)
    (h₃ : ¬ 3 ∣ u ∨ ¬ 3 ∣ n) : value u v n ≠ 0 := by
  intro z
  by_cases du : 3 ∣ n-u
  · exact sub_v_ne (by omega) (by omega) z
      (coprime_zero hu hv hs hc (by omega) (by omega) (by omega))
  exact sub_u_ne hu (by omega) z (coprime_zero hu hv hs hc (by omega) (by omega) du)

/-- Every sufficiently late multiple of four outside the multiples of
three is winning and has no losing division option. -/
theorem four (hu : 0 < u) (hv : u < v) (hs : 6 ∣ u+v) (odd : ¬ 2 ∣ u)
    (hc : PaperBound u v c) (hn : 2*(cutoff u v c + v) ≤ n)
    (h₄ : 4 ∣ n) (h₃ : ¬ 3 ∣ n) :
    value u v n ≠ 0 ∧ 0 ∉ divValues u v n := by
  refine ⟨even_ne hu hv hs odd hc (by omega) (by omega) (.inr h₃),?_⟩
  intro g
  rcases gate_cases g with ⟨_,z⟩|⟨h,_⟩
  · exact even_ne hu hv hs odd hc (by omega) (by omega) (.inr (by omega)) z
  exact h₃ h

/-- Both division targets of an even heap divisible by three but not
by nine are winning. An odd half is excluded by its own exact third. -/
theorem six (hu : 0 < u) (hv : u < v) (hs : 6 ∣ u+v) (odd : ¬ 2 ∣ u)
    (unit : ¬ 3 ∣ u) (hc : PaperBound u v c) (hn : 6*(cutoff u v c + v) ≤ n)
    (h₆ : 6 ∣ n) (h₉ : ¬ 9 ∣ n) :
    value u v n ≠ 0 ∧ 0 ∉ divValues u v n := by
  have win (m : Nat) (lo : cutoff u v c + v ≤ m) (he : 2 ∣ m) :
      value u v m ≠ 0 := even_ne hu hv hs odd hc lo he (.inl unit)
  refine ⟨win n (by omega) (by omega),?_⟩
  intro g
  rcases gate_cases g with ⟨_,z⟩|⟨_,z⟩
  · by_cases e : 2 ∣ n/2
    · exact win (n/2) (by omega) e z
    have p := coprime_zero hu hv hs hc (n := n/6) (by omega) (by omega) (by omega)
    exact quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(n/6) = n/2 by omega]) p
  exact win (n/3) (by omega) (by omega) z

theorem twelve (hu : 0 < u) (hv : u < v) (hs : 12 ∣ u+v) (c : Nat) :
    ¬ PaperBound u v c := by
  have h₆ : 6 ∣ u+v := by omega
  by_cases e : 2 ∣ u
  · exact even_steps hu hv h₆ e c
  intro hc
  let n := 12*(cutoff u v c + v)+4
  have h (j : Nat) :
      value u v (n+j*(u+v)) ≠ 0 ∧ 0 ∉ divValues u v (n+j*(u+v)) := by
    have : 12 ∣ j*(u+v) := Nat.dvd_mul_left_of_dvd hs j
    unfold n
    exact four hu hv h₆ e hc (by omega) (by omega) (by omega)
  exact impossible hu hv (track_bound hu hv hc (n := n) (by unfold n; omega)
    (fun j _ _ => (h j).2) (h c).1)

theorem eighteen (hu : 0 < u) (hv : u < v) (hs : 18 ∣ u+v) (unit : ¬ 3 ∣ u)
    (c : Nat) : ¬ PaperBound u v c := by
  have h₆ : 6 ∣ u+v := by omega
  by_cases e : 2 ∣ u
  · exact even_steps hu hv h₆ e c
  intro hc
  let n := 18*(cutoff u v c + v)+6
  have h (j : Nat) :
      value u v (n+j*(u+v)) ≠ 0 ∧ 0 ∉ divValues u v (n+j*(u+v)) := by
    have : 18 ∣ j*(u+v) := Nat.dvd_mul_left_of_dvd hs j
    unfold n
    exact six hu hv h₆ e unit hc (by omega) (by omega) (by omega)
  exact impossible hu hv (track_bound hu hv hc (n := n) (by unfold n; omega)
    (fun j _ _ => (h j).2) (h c).1)

end IMark.Long.SumSix
