import IMark.Arithmetic

/-!
# A criterion for uniform convergence

We compare with the seed and window conventions of Nivasch–Rubinstein.
The positive results apply to arbitrary seeds. The counterexamples use
only seeds consisting of zeros or ones, legal even if repeated moves to
the same heap are counted just once.
-/

namespace IMark

variable {s n c m b : Nat} {D : List Nat} {f g : Nat → Nat}

/-- A legal trace in the paper's sense. -/
def Legal (s : Nat) (D : List Nat) (n : Nat) (f : Nat → Nat) : Prop :=
  Follows s D n f ∧ ∀ i, n ≤ i → i < n + s → f i ≤ (moves s D i).length

/-- Two traces with legal seeds agree on all `s` positions starting at
offset `c`. This is the pairwise, one-block definition in §2. -/
def PaperBound (s : Nat) (D : List Nat) (c : Nat) : Prop :=
  s ≤ c ∧ ∀ n f g, Legal s D n f → Legal s D n g →
    ∀ m, n + c ≤ m → m < n + c + s → f m = g m

theorem ConvergesIn.paper (h : ConvergesIn s D c) : PaperBound s D c := by
  refine ⟨h.1, ?_⟩
  intro n f g hf hg m hm _
  exact (h.2 n f hf.1 m hm).trans (h.2 n g hg.1 m hm).symm

theorem PaperBound.tail (h : PaperBound s D c) (hs : 0 < s)
    (hf : Legal s D n f) (hg : Legal s D n g) (hm : n + c ≤ m) : f m = g m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : m < n + c + s
    · exact h.2 n f g hf hg m hm he
    rw [hf.1 m (by omega), hg.1 m (by omega), ih (m - s) (by omega) (by omega)]

theorem legal_const (hs : 0 < s) (hn : s ≤ n) (hb : b ≤ 1) :
    Legal s D n (guess s D n (fun _ => b)) := by
  refine ⟨guess_follows hs _ _ _, ?_⟩
  intro i hi htop
  rw [guess_seed D _ htop]
  simp only [moves, ite_eq_left (show 0 < s ∧ s ≤ i from ⟨hs, by omega⟩),
    List.length_cons]
  omega

/-- A strong upper bound and optimality even for the paper's smaller
set of legal seeds. -/
def Sharp (s : Nat) (D : List Nat) (c : Nat) : Prop :=
  ConvergesIn s D c ∧ ∀ k, PaperBound s D k → c ≤ k

theorem sharp_of_witness (hs : 0 < s) (hu : ConvergesIn s D c)
    (hf : Legal s D n f) (hg : Legal s D n g)
    (hne : f (n + (c - 1)) ≠ g (n + (c - 1))) : Sharp s D c := by
  refine ⟨hu, ?_⟩
  intro k hk
  apply Classical.byContradiction
  intro h
  exact hne (hk.tail hs hf hg (by omega))

/-- The residue class 1 modulo s never has any division move if no
divisor is coprime to s. The two seed choices remain out of phase. -/
theorem no_coprime_no_convergence (hs : 0 < s)
    (h : ∀ d ∈ D, Nat.gcd s d ≠ 1) (c : Nat) : ¬ PaperBound s D c := by
  intro hc
  let a := 1 + s
  let f := guess s D a (fun _ => 0)
  let g := guess s D a (fun _ => 1)
  have ha : s ≤ a := by unfold a; omega
  have hf : Legal s D a f := legal_const hs ha (by decide)
  have hg : Legal s D a g := legal_const hs ha (by decide)
  have off (i : Nat) : ¬ Gate s D (a + i * s) := by
    intro ht
    obtain ⟨d, hd, _, _, hdvd, _⟩ := gate_iff.mp ht
    have hh := Nat.gcd_dvd_gcd_of_dvd_right s hdvd
    have he : Nat.gcd s (a + i * s) = 1 := by simp [a]
    rw [he] at hh
    exact h d hd (Nat.eq_one_of_dvd_one hh)
  have phase (i : Nat) : ¬ (f (a + i * s) = 0 ↔ g (a + i * s) = 0) := by
    induction i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, f, g]
      rw [guess_seed D _ (by omega), guess_seed D _ (by omega)]
      decide
    | succ i ih =>
      have hstep : a + s ≤ a + (i + 1) * s := by rw [Nat.succ_mul]; omega
      rw [hf.1.zero hstep, hg.1.zero hstep]
      simp only [off (i + 1), not_false_eq_true, and_true]
      simp only [Nat.succ_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
      omega
  have hle := Nat.mul_le_mul_left c hs
  have he := hc.tail hs hf hg (m := a + c * s) (by omega)
  exact phase c (by rw [he])

/-- Complete criterion in the family where no divisor divides the step.
There need not be a common prime factor of all the moves for convergence
to fail. For example take s = 6 and D = [4, 9]. -/
theorem classification (hs : 0 < s) (hD : ∀ d ∈ D, 1 < d)
    (havoid : ∀ d ∈ D, ¬ d ∣ s) :
    (∃ c, PaperBound s D c) ↔ ∃ d ∈ D, Nat.gcd s d = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    apply Classical.byContradiction
    intro hn
    exact no_coprime_no_convergence hs (fun d hd he => hn ⟨d, hd, he⟩) c hc
  · rintro ⟨d, hd, he⟩
    exact ⟨_, (subtract_coprime hs hD havoid hd he).paper⟩

end IMark
