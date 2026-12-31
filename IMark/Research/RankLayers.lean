import IMark.LongGame

/-!
# A two-way reduction of mex synchronization to binary synchronization

The letter for level `j` is true exactly when the real value is smaller
than `j` or a division move has value `j`.  Once the lower levels agree,
membership in level `j` evolves by the same Boolean rule as level zero.

The converse matters here. Even binary seeds inconsistent with the lower
levels can be realized by a legal mex trace after discarding two windows.
Thus each level is a necessary test as well as part of a sufficient test.
-/

namespace IMark.Long.Rank

variable {u v j a b m c k : Nat} {f g : Nat → Nat} {p q B : Nat → Bool}

/-- One binary layer with an externally supplied sequence of blocked positions. -/
def Tracks (u v a : Nat) (B p : Nat → Bool) : Prop :=
  ∀ m, a + v ≤ m → p m = !(B m || p (m - u) || p (m - v))

def Sync (u v c : Nat) (B : Nat → Bool) : Prop :=
  ∀ a p q, Tracks u v a B p → Tracks u v a B q →
    ∀ m, a + c ≤ m → p m = q m

def block (u v j m : Nat) : Bool :=
  decide (value u v m < j ∨ j ∈ divValues u v m)

def bit (j : Nat) (f : Nat → Nat) (m : Nat) : Bool := decide (f m = j)

private def Below (j x y : Nat) : Prop :=
  ∀ k, k < j → (x = k ↔ y = k)

private theorem Below.lt {x y : Nat} (h : Below j x y) : x < j ↔ y < j := by
  constructor
  · intro hx
    have := (h x hx).mp rfl
    omega
  · intro hy
    have := (h y hy).mpr rfl
    omega

private theorem mex_below {X Y : List Nat}
    (h : ∀ k, k < j → (k ∈ X ↔ k ∈ Y)) : Below j (mex X) (mex Y) := by
  intro k hk
  have h₁ := mex_not_mem X
  have h₂ := mex_not_mem Y
  constructor
  · intro e
    by_cases lt : mex X < mex Y
    · exact False.elim (h₁ ((h _ (by omega)).mpr (mem_of_lt_mex lt)))
    by_cases gt : mex Y < mex X
    · exact False.elim (h₂ ((h _ (by omega)).mp (mem_of_lt_mex gt)))
    omega
  · intro e
    by_cases lt : mex X < mex Y
    · exact False.elim (h₁ ((h _ (by omega)).mpr (mem_of_lt_mex lt)))
    by_cases gt : mex Y < mex X
    · exact False.elim (h₂ ((h _ (by omega)).mp (mem_of_lt_mex gt)))
    omega

private theorem mex_hit (X : List Nat) :
    mex X = j ↔ ¬ mex X < j ∧ j ∉ X := by
  constructor
  · intro h
    exact ⟨by omega, by rw [← h]; exact mex_not_mem X⟩
  · rintro ⟨h, he⟩
    have h' : ¬ j < mex X := fun k => he (mem_of_lt_mex k)
    omega

private theorem advance (hu : 0 < u) (hv : u < v)
    (hf : Follows u v a f) (hm : a + v ≤ m)
    (h₁ : Below j (f (m-u)) (value u v (m-u)))
    (h₂ : Below j (f (m-v)) (value u v (m-v))) :
    Below j (f m) (value u v m) := by
  rw [hf m hm, real_follows hu hv a m hm]
  apply mex_below
  intro k hk
  simp only [List.mem_cons, eq_comm (a := k), h₁ k hk, h₂ k hk]

private theorem bit_step (hf : Follows u v a f) (hm : a + v ≤ m)
    (h : Below j (f m) (value u v m)) :
    bit j f m = !(block u v j m || bit j f (m - u) || bit j f (m - v)) := by
  apply Bool.eq_iff_iff.mpr
  have h' := h.lt
  rw [hf m hm] at h'
  simp only [bit, block, hf m hm, decide_eq_true_eq, mex_hit, h', List.mem_cons,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  grind

private theorem propagate (hf : Follows u v a f) (hab : a ≤ b)
    (h : ∀ m, b ≤ m → Below j (f m) (value u v m)) :
    Tracks u v b (block u v j) (bit j f) := by
  intro n hn
  exact bit_step hf (by omega) (h n (by omega))

private theorem mex_le_length (X : List Nat) : mex X ≤ X.length := by
  have h : List.range (mex X) ⊆ X := by
    intro i hi
    exact mem_of_lt_mex (List.mem_range.mp hi)
  simpa using (List.nodup_range (n := mex X)).length_le_of_subset h

private theorem follows_size (hf : Follows u v a f) (hm : a + v ≤ m) :
    f m ≤ 4 := by
  rw [hf m hm]
  apply Nat.le_trans (mex_le_length _)
  have h := List.length_filterMap_le
    (f := fun d => if 1 < d ∧ 0 < m ∧ d ∣ m then some (m / d) else none)
    (l := [2,3])
  simp only [divValues, divisions, List.length_cons, List.length_map]
  simp only [List.length_cons, List.length_nil] at h
  omega

private theorem covers (hu : 0 < u) (hv : u < v)
    (tests : ∀ j, j < 4 → Sync u v c (block u v j))
    (hf : Follows u v a f) (hj : j ≤ 4) (hm : a + j * c ≤ m) :
    Below j (f m) (value u v m) := by
  induction j generalizing m with
  | zero => intro k hk; omega
  | succ j ih =>
    rw [Nat.succ_mul] at hm
    have hlow := fun n hn => ih (m := n) (by omega) hn
    have hreal : ∀ n, a + j * c ≤ n → Below j (value u v n) (value u v n) :=
      fun _ _ _ _ => Iff.rfl
    have hit := tests j (by omega) (a + j * c) _ _
      (propagate hf (by omega) hlow)
      (propagate (real_follows hu hv a) (by omega) hreal) m (by omega)
    intro k hk
    by_cases he : k = j
    · subst k
      simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp hit
    exact hlow m (by omega) k (by omega)

/-- Equal bounds for the four Boolean layers give a bound for the full game. -/
theorem of_layers (hu : 0 < u) (hv : u < v) (hc : v ≤ c)
    (tests : ∀ j, j < 4 → Sync u v c (block u v j)) :
    PaperBound u v (4 * c) := by
  have full (a f) (hf : Follows u v a f) (n) (hn : a + 4 * c ≤ n) :
      f n = value u v n := by
    have h := covers hu hv tests hf (Nat.le_refl 4) hn
    have h₁ := follows_size hf (m := n) (by omega)
    have h₂ := follows_size (real_follows hu hv a) (m := n) (by omega)
    by_cases l : f n < 4
    · exact ((h _ l).mp rfl).symm
    by_cases r : value u v n < 4
    · exact (h _ r).mpr rfl
    omega
  refine ⟨by omega, ?_⟩
  intro a f g hf hg n hn _
  exact (full a f hf.1 n hn).trans (full a g hg.1 n hn).symm

/-- Syncing the first two layers in succession suffices to certify all
positions of small true value. The two time bounds may differ. -/
theorem low_coverage (hu : 0 < u) (hv : u < v)
    (h₀ : Sync u v b (block u v 0)) (h₁ : Sync u v c (block u v 1))
    (hf : Follows u v a f) (hm : a + (b + c) ≤ m) (he : value u v m < 2) :
    f m = value u v m := by
  have hr := real_follows hu hv a
  have hraw (s : Nat → Nat) : ∀ n, a ≤ n → Below 0 (s n) (value u v n) :=
    fun _ _ _ hk => False.elim (by omega)
  have hlow : ∀ n, a + b ≤ n → Below 1 (f n) (value u v n) := by
    intro n hn k hk
    have e := h₀ a _ _ (propagate hf (by omega) (hraw f))
      (propagate hr (by omega) (hraw _)) n hn
    rw [show k = 0 by omega]
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp e
  by_cases hz : value u v m = 0
  · exact (hlow m (by omega) _ (by omega)).mpr rfl
  have hself : ∀ n, a+b ≤ n → Below 1 (value u v n) (value u v n) :=
    fun _ _ _ _ => Iff.rfl
  have e := h₁ (a+b) _ _ (propagate hf (by omega) hlow)
    (propagate hr (by omega) hself) m (by omega)
  have h : f m = 1 ↔ value u v m = 1 := by
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp e
  exact (h.mpr (by omega)).trans (by omega)

private def lift (u v a j : Nat) (p : Nat → Bool) (m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a + 2 * v ≤ m then
    mex (lift u v a j p (m - v) :: lift u v a j p (m - u) :: divValues u v m)
  else if value u v m < j then value u v m else if p m then j else j+1
termination_by m
decreasing_by all_goals omega

private theorem lift_follows (hu : 0 < u) (hv : u < v) :
    Follows u v (a + v) (lift u v a j p) := by
  intro n hn
  rw [lift, ite_eq_left ⟨hu, hv, by omega⟩]

private theorem lift_legal (hu : 0 < u) (hv : u < v) :
    Legal u v (a + 2 * v) (lift u v a j p) := by
  have hf : Follows u v (a + v) (lift u v a j p) := lift_follows hu hv
  refine ⟨fun n hn => hf n (by omega), ?_⟩
  intro n hn _
  rw [hf n (by omega)]
  apply Nat.le_trans (mex_le_length _)
  simp [moves, IMark.moves, hu, show 0 < v by omega, show v ≤ n by omega,
    show u ≤ n by omega, divValues]

private theorem lift_bit (hu : 0 < u) (hv : u < v)
    (hp : Tracks u v a (block u v j) p) (hm : a + v ≤ m) :
    Below j (lift u v a j p m) (value u v m) ∧
      bit j (lift u v a j p) m = p m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : a + 2 * v ≤ n
    · have h₁ := ih (n-u) (by omega) (by omega)
      have h₂ := ih (n-v) (by omega) (by omega)
      have hf : Follows u v (a + v) (lift u v a j p) := lift_follows hu hv
      have h := advance hu hv hf (by omega) h₁.1 h₂.1
      exact ⟨h, by rw [bit_step hf (by omega) h, h₁.2, h₂.2, ← hp n hm]⟩
    · unfold bit
      rw [lift, ite_eq_right (by omega)]
      by_cases h : value u v n < j
      · have hn' : p n = false := by rw [hp n hm]; simp [block, h]
        rw [ite_eq_left h, hn']
        exact ⟨fun _ _ => Iff.rfl, by simp [show value u v n ≠ j by omega]⟩
      rw [ite_eq_right h]
      cases hpn : p n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨fun _ _ => by omega, by simp⟩

/-- Each binary layer is also necessary. The two discarded windows ensure
that arbitrary binary seeds have become compatible with legal mex play. -/
theorem to_layer (hu : 0 < u) (hv : u < v)
    (h : PaperBound u v c) (j : Nat) :
    Sync u v (2 * v + c) (block u v j) := by
  intro a p q hp hq n hn
  have h₁ := (lift_bit hu hv hp (m := n) (by omega)).2
  have h₂ := (lift_bit hu hv hq (m := n) (by omega)).2
  have eq := h.tail hu hv (lift_legal (a := a) (j := j) (p := p) hu hv)
    (lift_legal (j := j) (p := q) hu hv) (m := n) (by omega)
  rw [← h₁, ← h₂, bit, bit, eq]

end IMark.Long.Rank
