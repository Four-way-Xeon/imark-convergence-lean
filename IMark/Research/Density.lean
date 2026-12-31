import IMark.Research.Tracks

/-!
# A sharp density criterion for the two starred rows

On five consecutive heaps the subtraction edges form a pentagon. Hence
at most two values can be zero. When every sliding window attains this
maximum, the zero pattern repeats with period five. A uniform convergence
bound therefore forces a quantitative gap below density two fifths.

All statements use integer counts, including the upper Banach density
condition, so no real analysis library is needed.
-/

namespace IMark.Long.Density

open Tracks

variable {u v a c r x y A B L N t : Nat}

def Row (u v : Nat) : Prop := (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)

/-- Sum a function on the half-open interval `[a, a+N)`. -/
def total (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | N+1 => f a + total f (a+1) N

theorem total_add (f : Nat → Nat) (a L N : Nat) :
    total f a (L+N) = total f a L + total f (a+L) N := by
  induction L generalizing a with
  | zero => simp [total]
  | succ L ih =>
    rw [Nat.succ_add, total, total, ih]
    rw [show a+1+L = a+(L+1) by omega]
    omega

theorem slide (f : Nat → Nat) (a N : Nat) :
    total f a N + f (a+N) = f a + total f (a+1) N := by
  have h := total_add f a N 1
  simpa only [total, Nat.add_zero] using h.symm

/-- Indicator of a true zero. -/
def mark (u v x : Nat) : Nat := if value u v x = 0 then 1 else 0

theorem mark_iff : mark u v x = 1 ↔ value u v x = 0 := by simp [mark]

private theorem mark_le (u v x : Nat) : mark u v x ≤ 1 := by
  unfold mark
  split <;> omega

/-- Number of true zeros among `N` consecutive heaps starting at `a`. -/
def count (u v a N : Nat) : Nat := total (mark u v) a N

def window (u v a : Nat) : Nat := count u v a 5

private theorem window_eq (u v a : Nat) :
    window u v a = mark u v a + mark u v (a+1) + mark u v (a+2) +
      mark u v (a+3) + mark u v (a+4) := by
  simp [window, count, total, Nat.add_assoc]

theorem edge (hs : 0 < u) (hv : u < v) (a s : Nat) (he : s = u ∨ s = v) :
    mark u v a + mark u v (a+s) ≤ 1 := by
  by_cases hz : value u v a = 0
  · have hn : value u v (a+s) ≠ 0 := by
      rcases he with rfl | rfl
      · exact add_u_ne hs hz
      · exact add_v_ne (by omega) hz
    simp [mark, hz, hn]
  simpa [mark, hz] using mark_le u v (a+s)

private theorem phase_of_pair (hx : mark u v x = 1) (hy : mark u v y = 1)
    (hl : a ≤ x) (hr : x ≤ a+4) (hl' : a ≤ y) (hr' : y ≤ a+4)
    (hm : (x+u+u) % 5 = y % 5) : ∃ r, Pattern u v a (a+4) r := by
  refine ⟨x+u, ?_⟩
  intro z hlo hhi hf
  unfold flank at hf
  have : z = x ∨ z = y := by omega
  rcases this with rfl | rfl
  · exact mark_iff.mp hx
  · exact mark_iff.mp hy

private theorem pentagon {p q r s t : Nat} (ha : p+q ≤ 1) (hb : q+r ≤ 1)
    (hc : r+s ≤ 1) (hd : s+t ≤ 1) (he : p+t ≤ 1) :
    p+q+r+s+t ≤ 2 ∧ (2 ≤ p+q+r+s+t →
      (p=1 ∧ r=1) ∨ (q=1 ∧ s=1) ∨ (r=1 ∧ t=1) ∨
      (s=1 ∧ p=1) ∨ (t=1 ∧ q=1)) := by omega

/-- In either row a maximum independent set in a five-heap window picks
out the two indicated residue classes. -/
theorem window_info (h : Row u v) (a : Nat) :
    window u v a ≤ 2 ∧ (window u v a = 2 → ∃ r, Pattern u v a (a+4) r) := by
  rw [window_eq]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e (x s : Nat) (he : s = 1 ∨ s = 4) :=
      edge (by decide : 0 < 1) (by decide : 1 < 4) x s he
    obtain ⟨h₂, hp⟩ := pentagon (e a 1 (by decide)) (e (a+1) 1 (by decide))
      (e (a+2) 1 (by decide)) (e (a+3) 1 (by decide)) (e a 4 (by decide))
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₂ hp
    refine ⟨by omega, ?_⟩
    intro he
    rcases hp (by omega) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    all_goals exact phase_of_pair hx hy (by omega) (by omega) (by omega) (by omega) (by omega)
  · have e (x s : Nat) (he : s = 2 ∨ s = 3) :=
      edge (by decide : 0 < 2) (by decide : 2 < 3) x s he
    have e₃ : mark 2 3 (a+4) + mark 2 3 (a+1) ≤ 1 := by
      rw [Nat.add_comm]
      exact e (a+1) 3 (by decide)
    obtain ⟨h₂, hp⟩ := pentagon (e a 2 (by decide)) (e (a+2) 2 (by decide))
      e₃ (e (a+1) 2 (by decide)) (e a 3 (by decide))
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₂ hp
    refine ⟨by omega, ?_⟩
    intro he
    rcases hp (by omega) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    all_goals exact phase_of_pair hx hy (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Equality of adjacent window counts implies equality of the lost and
gained indicators. Thus consecutive full windows have a common phase. -/
theorem full_pattern (h : Row u v) (ha : a ≤ B)
    (hf : ∀ x, a ≤ x → x ≤ B → window u v x = 2) :
    ∃ r, Pattern u v a (B+4) r := by
  obtain ⟨r, hp⟩ := (window_info h a).2 (hf a (by omega) ha)
  refine ⟨r, ?_⟩
  intro x hlo hhi hx
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases he : x ≤ a+4
    · exact hp x hlo he hx
    have hz := mark_iff.mpr (ih (x-5) (by omega) (by omega) (by omega)
      (by unfold flank at *; omega))
    have h₁ := hf (x-5) (by omega) (by omega)
    have h₂ := hf (x-5+1) (by omega) (by omega)
    unfold window count at h₁ h₂
    have hs := slide (mark u v) (x-5) 5
    rw [show x-5+5 = x by omega] at hs
    exact mark_iff.mp (by omega)

/-! ## The density loss forced by a uniform bound -/

private theorem window_sum (u v A N : Nat) :
    total (window u v) A N =
      count u v A N + count u v (A+1) N + count u v (A+2) N +
      count u v (A+3) N + count u v (A+4) N := by
  induction N generalizing A with
  | zero => simp [total, count]
  | succ N ih =>
    rw [total, ih, window_eq]
    simp only [count, total, Nat.add_assoc, Nat.reduceAdd]
    omega

/-- The four initial heaps are counted fewer than five times. Their
missing contributions have weights 4, 3, 2, 1 and sum to at most 7. -/
theorem initial_loss (h : Row u v) (A N : Nat) :
    5 * count u v A N ≤ total (window u v) A N + 7 := by
  have hs (x : Nat) : count u v x N ≤ mark u v x + count u v (x+1) N := by
    unfold count
    have := slide (mark u v) x N
    omega
  have h₀ := hs A
  have h₁ := hs (A+1)
  have h₂ := hs (A+2)
  have h₃ := hs (A+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃
  have hw := (window_info h A).1
  rw [window_eq] at hw
  rw [window_sum]
  have := mark_le u v A
  omega

private theorem window_cap (h : Row u v) (A N : Nat) :
    total (window u v) A N ≤ 2*N := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    rw [total]
    have := ih (A+1)
    have := (window_info h A).1
    omega

theorem count_le (h : Row u v) (A N : Nat) : 5 * count u v A N ≤ 2*N + 7 := by
  have := initial_loss h A N
  have := window_cap h A N
  omega

private theorem all_full (h : Row u v) (he : total (window u v) A N = 2*N) :
    ∀ x, A ≤ x → x < A+N → window u v x = 2 := by
  induction N generalizing A with
  | zero => intro x hlo hhi; omega
  | succ N ih =>
    rw [total] at he
    have := (window_info h A).1
    have := window_cap h (A+1) N
    intro x hlo hhi
    by_cases hx : x = A
    · subst x
      omega
    exact ih (A := A+1) (by omega) x (by omega) (by omega)

private theorem block_loss (h : Row u v) (hl : 0 < L)
    (hg : ∀ a r, ¬ Pattern u v a (a+L+3) r) (A : Nat) :
    total (window u v) A L + 1 ≤ 2*L := by
  by_cases he : total (window u v) A L = 2*L
  · obtain ⟨r, hp⟩ := full_pattern h (a := A) (B := A+L-1) (by omega)
      (fun x hlo hhi => all_full h he x hlo (by omega))
    rw [show A+L-1+4 = A+L+3 by omega] at hp
    exact False.elim (hg A r hp)
  have := window_cap h A L
  omega

/-- Every complete block of `L` window starts costs at least one unit
when no interval of length `L+4` has the two prescribed zero classes. -/
theorem density_gap (h : Row u v) (hl : 0 < L)
    (hg : ∀ a r, ¬ Pattern u v a (a+L+3) r) (A N : Nat) :
    5 * count u v A N + N/L ≤ 2*N + 7 := by
  have hmult (t : Nat) : total (window u v) A (L*t) + t ≤ 2*(L*t) := by
    induction t with
    | zero => simp [total]
    | succ t ih =>
      rw [Nat.mul_succ, total_add]
      have := block_loss h hl hg (A+L*t)
      omega
  have ht := total_add (window u v) A (L*(N/L)) (N%L)
  have he := Nat.div_add_mod N L
  rw [he] at ht
  have := hmult (N/L)
  have := window_cap h (A+L*(N/L)) (N%L)
  have := initial_loss h A N
  omega

theorem gap14 (hc : PaperBound 1 4 c) (A N : Nat) :
    5 * count 1 4 A N + N/(c+41) ≤ 2*N + 7 := by
  apply density_gap (Or.inl ⟨rfl, rfl⟩ : Row 1 4) (by omega) _ A N
  intro a r hp
  have := bound14 hc hp
  omega

theorem gap23 (hc : PaperBound 2 3 c) (A N : Nat) :
    5 * count 2 3 A N + N/(c+32) ≤ 2*N + 7 := by
  apply density_gap (Or.inr ⟨rfl, rfl⟩ : Row 2 3) (by omega) _ A N
  intro a r hp
  have := bound23 hc hp
  omega

/-! ## Maximum upper Banach density -/

/-- For every positive denominator `k`, there are arbitrarily long
intervals on which the fraction of zeros is at least `2/5 - 1/(5k)`.
Together with `count_le` this expresses upper Banach density `2/5`. -/
def Maximal (u v : Nat) : Prop :=
  ∀ k, 0 < k → ∀ M, ∃ A N, M ≤ N ∧ 2*N ≤ 5 * count u v A N + N/k

private theorem pattern_five (h : Row u v) (hp : Pattern u v A B r)
    (hl : A ≤ a) (hr : a+4 ≤ B) : 2 ≤ count u v a 5 := by
  have hu : u = 1 ∨ u = 2 := h.imp And.left And.left
  let x := a + (r+10-u-a%5)%5
  let y := a + (r+u+5-a%5)%5
  have hx : (x+u)%5 = r%5 := by unfold x; omega
  have hy : y%5 = (r+u)%5 := by unfold y; omega
  have hlx : a ≤ x ∧ x ≤ a+4 := by unfold x; omega
  have hly : a ≤ y ∧ y ≤ a+4 := by unfold y; omega
  have hne : x ≠ y := by omega
  have zx := mark_iff.mpr (hp x (by omega) (by omega) (Or.inl hx))
  have zy := mark_iff.mpr (hp y (by omega) (by omega) (Or.inr hy))
  change 2 ≤ window u v a
  rw [window_eq]
  have hxc : x = a ∨ x = a+1 ∨ x = a+2 ∨ x = a+3 ∨ x = a+4 := by omega
  have hyc : y = a ∨ y = a+1 ∨ y = a+2 ∨ y = a+3 ∨ y = a+4 := by omega
  rcases hxc with h | h | h | h | h <;> rw [h] at zx hne
  all_goals rcases hyc with j | j | j | j | j <;> rw [j] at zy hne <;> omega

private theorem pattern_count (h : Row u v) (hp : Pattern u v A B r)
    (hl : A+5*t ≤ B) : 2*t ≤ count u v A (5*t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Nat.mul_succ 5 t] at hl ⊢
    have hprev := ih (by omega)
    have hb := pattern_five h hp (a := A+5*t) (by omega) (by omega)
    unfold count at hprev hb ⊢
    rw [total_add]
    omega

theorem maximal_of_patterns (h : Row u v) (hp : ArbitrarilyLong u v) : Maximal u v := by
  intro k _ M
  obtain ⟨A, _, hg⟩ := hp (5*M)
  have := pattern_count h hg (t := M) (by omega)
  exact ⟨A, 5*M, by omega, Nat.le_trans (by omega) (Nat.le_add_right _ _)⟩

theorem patterns_of_maximal (h : Row u v) (hm : Maximal u v) : ArbitrarilyLong u v := by
  intro L
  apply Classical.byContradiction
  intro hn
  let K := L+1
  have hK : 0 < K := by unfold K; omega
  have hg : ∀ a r, ¬ Pattern u v a (a+K+3) r := by
    intro a r hp
    apply hn
    exact ⟨a, r, fun x hlo hhi hx => hp x hlo (by unfold K; omega) hx⟩
  obtain ⟨A, N, hl, hd⟩ := hm (2*K) (by omega) (16*K)
  have hq : 16 ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr hl
  rw [Nat.mul_comm 2 K, ← Nat.div_div_eq_div_mul] at hd
  have := density_gap h hK hg A N
  omega

theorem maximal_iff (h : Row u v) : Maximal u v ↔ ArbitrarilyLong u v :=
  ⟨patterns_of_maximal h, maximal_of_patterns h⟩

theorem no_bound14 (h : Maximal 1 4) : ¬ ∃ c, PaperBound 1 4 c :=
  Tracks.no_bound14 (patterns_of_maximal (Or.inl ⟨rfl, rfl⟩) h)

theorem no_bound23 (h : Maximal 2 3) : ¬ ∃ c, PaperBound 2 3 c :=
  Tracks.no_bound23 (patterns_of_maximal (Or.inr ⟨rfl, rfl⟩) h)

end IMark.Long.Density
