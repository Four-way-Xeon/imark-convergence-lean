import IMark.Research.SparseFull

/-!
# Exact start intervals for a fixed numerical settling time

The absolute time of full agreement is monotone as the start advances.
It therefore suffices to identify the first and last starts at which
all legal plays first agree from a given absolute heap onwards.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a n b k s m r c : Nat} {f g : Nat → Nat}

theorem legal_later (hu : 0 < u) (hv : u < v) (hf : Legal u v a f) (b : Nat) :
    Legal u v (a+b) f := by
  refine ⟨fun i hi => hf.1 i (by omega),?_⟩
  intro i hi _
  by_cases hs : i < a+v
  · exact hf.2 _ (by omega) hs
  have ht : ∀ xs : List Nat, mex xs ≤ xs.length := by
    intro xs
    have sub : List.range (mex xs) ⊆ xs := fun _ hj => mem_of_lt_mex (List.mem_range.mp hj)
    simpa using List.nodup_range.length_le_of_subset sub
  rw [hf.1 _ (by omega)]
  apply Nat.le_trans (ht _)
  simp [moves,IMark.moves,divValues,hu,show 0 < v by omega,
    show u ≤ i by omega,show v ≤ i by omega]

/-- Any full numerical bound for a later restart also bounds earlier play,
with an offset. This holds for both starred games and all waiting times. -/
theorem FullBound.earlier (hu : 0 < u) (hv : u < v) (h : FullBound u v (a+b) c) :
    FullBound u v a (b+c) :=
  fun _ _ hf hg _ hi => h _ _ (legal_later hu hv hf _) (legal_later hu hv hg _) _ (by omega)

theorem Numerical.later (h : Numerical u v a n r s) (hc : FullBound u v (a+b) c) :
    n ≤ b+c :=
  (h.exact _).mp (hc.earlier h.valid.1 h.valid.2.1)

/-- The same absolute deadline works at any earlier starting point. -/
theorem FullBound.pull (hu : 0 < u) (hv : u < v) (h : FullBound u v a n)
    (hb : b ≤ a) (hc : a+n ≤ b+c) : FullBound u v b c := by
  have e : FullBound u v (b+(a-b)) n := by rwa [Nat.add_sub_of_le hb]
  exact fun _ _ hf hg _ hi => e.earlier hu hv _ _ hf hg _ (by omega)

/-- One step to the left of a flip, there is no longer a numerical
discrepancy at the last possible heap of the original start. -/
theorem Flip.before_full (h : Flip u v a m k) (hn : Numerical u v a n r s) :
    FullBound u v (a-1) n := by
  have ha := h.valid
  have hcut : cut u ≤ 10 := by unfold cut; split <;> decide
  have hpos := hn.valid
  intro f g hf hg i hi
  have ef : Follows u v a f := fun _ j => hf.1 _ (by omega)
  have eg : Follows u v a g := fun _ j => hg.1 _ (by omega)
  by_cases he : a+n ≤ i
  · exact hn.tail _ _ ef eg _ he
  have hz := (h.before _).mpr (Nat.le_refl _) f g hf hg (a+(m-1)) (by omega)
  rw [h.inverse _ ef,h.inverse _ eg] at hz
  rw [show i = a+(n-1) by omega,hn.last _ ef,hn.last _ eg]
  split <;> split <;> first | rfl | grind

/-- The last successful start and a failure one step later. -/
structure Edge (u v b k : Nat) : Prop where
  good : FullBound u v b k
  bad : ¬FullBound u v (b+1) (k-1)

/-- It suffices to check a final common value, its complete window,
and the all-zero seed at the next start. -/
theorem Edge.ofWindow (hu : 0 < u) (hv : u < v) (hb : v ≤ b) (hk : 0 < k)
    (z : Nat)
    (first : ∀ f, Follows u v b f → f (b+k) = z)
    (window : ∀ f g, Follows u v b f → Follows u v b g →
      ∀ i, i < v → f (b+k+i) = g (b+k+i))
    (bad : guess u v (b+1) 0 (b+k) ≠ z) : Edge u v b k := by
  refine ⟨fun _ _ hf hg => complete hu hv hf.1 hg.1 (window _ _ hf.1 hg.1),?_⟩
  intro h
  have hz := guess_legal hu hv hb (by decide : 0 ≤ 1)
  have he := h _ _ (guess_legal hu hv (by omega) (by decide : 0 ≤ 1))
    (legal_later hu hv hz 1) (b+k) (by omega)
  exact bad (he.trans (first _ hz.1))

/-- An absolute deadline t is attained if and only if the first full
settling offset from this start is t minus the start. -/
def AtHeap (u v b t : Nat) : Prop :=
  ∀ c, FullBound u v b c ↔ t ≤ b+c

/-- The same question about zero indicators alone. -/
def OutcomeAtHeap (u v b t : Nat) : Prop :=
  ∀ c, LocalBound u v b c ↔ t ≤ b+c

theorem LocalBound.pull (hu : 0 < u) (hv : u < v) (h : LocalBound u v a n)
    (hb : b ≤ a) (hc : a+n ≤ b+c) : LocalBound u v b c := by
  have e : LocalBound u v (b+(a-b)) n := by rwa [Nat.add_sub_of_le hb]
  exact fun _ _ hf hg _ hi =>
    e _ _ (legal_later hu hv hf _) (legal_later hu hv hg _) _ (by omega)

private theorem deadline_iff {B : Nat → Nat → Prop} {l : Nat}
    (ha : 0 < a) (hl : l < n)
    (pull : ∀ {x y p q}, B x p → y ≤ x → x+p ≤ y+q → B y q)
    (base : ∀ c, B a c ↔ n ≤ c) (left : B (a-1) n)
    (right : B (a+l) (n-l)) (bad : ¬ B (a+l+1) (n-l-1))
    (never : ∀ i, a ≤ i → ¬ B i 0) (b : Nat) :
    (∀ c, B b c ↔ a+n ≤ b+c) ↔ a ≤ b ∧ b ≤ a+l := by
  constructor
  · intro atb
    constructor
    · by_cases hb : a ≤ b
      · exact hb
      have lo : B b (a+n-1-b) := pull left (by omega) (by omega)
      have := (atb _).mp lo
      omega
    by_cases hb : b ≤ a+l
    · exact hb
    by_cases hd : b ≤ a+n
    · have he := (atb (a+n-b)).mpr (by omega)
      exact False.elim (bad (pull he (by omega) (by omega)))
    exact False.elim (never b (by omega) ((atb 0).mpr (by omega)))
  rintro ⟨hb,ht⟩ c
  constructor
  · intro hc
    have lo : B a (b+c-a) := pull hc hb (by omega)
    have := (base _).mp lo
    omega
  exact fun htime => pull right ht (by omega)

theorem LocalBound.seed (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (hc : c < v) :
    ¬ LocalBound u v a c := by
  intro h
  have eq := h _ _ (guess_legal hu hv ha (by decide : 0 ≤ 1))
    (guess_legal hu hv ha (by decide : 1 ≤ 1)) (a+c) (by omega)
  rw [guess,ite_eq_right (by omega),guess,ite_eq_right (by omega)] at eq
  exact Nat.one_ne_zero (eq.mp rfl)

theorem Flip.range (h : Flip u v a m k) (hn : Numerical u v a n r s)
    {l : Nat} (hl : l < n) (edge : Edge u v (a+l) (n-l)) (b : Nat) :
    AtHeap u v b (a+n) ↔ a ≤ b ∧ b ≤ a+l := by
  have ⟨hu,hv,ha,_,_⟩ := hn.valid
  apply deadline_iff (B := FullBound u v) (by omega) hl
    (FullBound.pull hu hv) hn.exact (h.before_full hn) edge.good edge.bad _ b
  intro i hi e
  exact LocalBound.seed hu hv (show v ≤ i by omega) (show 0 < v by omega)
    (fun _ _ hf hg _ hj => by rw [e _ _ hf hg _ hj])

theorem Flip.zero_range (h : Flip u v a n k) {l : Nat} (hl : l < n)
    (good : LocalBound u v (a+l) (n-l)) (bad : ¬LocalBound u v (a+l+1) (n-l-1))
    (b : Nat) : OutcomeAtHeap u v b (a+n) ↔ a ≤ b ∧ b ≤ a+l := by
  have hp := h.valid
  have ha : v ≤ a := by have hg := h.game; unfold Star at hg; omega
  have hc : cut u ≤ 10 := by unfold cut; split <;> decide
  have ⟨hu,hv⟩ := h.game.pos
  apply deadline_iff (B := LocalBound u v) (by omega) hl (LocalBound.pull hu hv)
    h.exact ((h.before _).mpr (by omega)) good bad _ b
  exact fun i hi => LocalBound.seed hu hv (by omega) (by omega)

end IMark.Long.Sparse
