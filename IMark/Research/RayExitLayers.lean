import IMark.Research.RayExitDepth

/-!
# Forecasting the first return using a fixed number of lookups

A tape contains one bit per heap, with true denoting a loss. Only
positions up to P are ever read from the input tape. Positions
in the forbidden classes above P are set to false at every layer.
-/

namespace IMark.Long.Rank.Phase14.Exit

open SparseWaves

abbrev Tape := Nat → Bool

def Prefix (P : Nat) (t : Tape) := ∀ i, i ≤ P → (t i = true ↔ Z i)

/-- Only the final two thirds of a prefix need to agree. -/
def Band (P : Nat) (t : Tape) :=
  ∀ i, P < 3*i → i ≤ P → (t i = true ↔ Z i)

def Gap (P N : Nat) := ∀ x, P < x → x < N → ¬ Bad x

def allowed (t : Tape) (x : Nat) : Bool :=
  decide (¬ t (x-1) = true ∧ ¬ t (x-4) = true ∧
    (2 ∣ x → ¬ t (x/2) = true) ∧ (3 ∣ x → ¬ t (x/3) = true))

def layer (P : Nat) (t : Tape) : Nat → Tape
  | 0 => fun x => if x ≤ P then t x else false
  | k+1 => fun x => if x ≤ P then t x else if Mask x then false
      else allowed (layer P t k) x

variable {P N x y k : Nat} {t : Tape}

theorem Prefix.band (pre : Prefix P t) : Band P t := fun i _ => pre i

theorem Child.margin (size : 5 ≤ P) (lo : P < x) (m : Child x y) : P < 3*y := by
  unfold Child at m
  omega

theorem Child.lower (lo : 4 ≤ x) (m : Child x y) : y < x := by
  unfold Child at m
  omega

theorem allowed_turn {F : Nat → Prop} (eq : F x ↔ Free 1 4 F x)
    (agree : ∀ y, Child x y → (t y=true ↔ F y)) : allowed t x = true ↔ F x := by
  rw [allowed,decide_eq_true_eq,eq,Free,agree _ (.inl rfl),agree _ (.inr (.inl rfl))]
  have half (d : 2 ∣ x) := agree (x/2) (.inr (.inr (.inl (by omega))))
  have third (d : 3 ∣ x) := agree (x/3) (.inr (.inr (.inr (by omega))))
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,fun e f => c e ((half e).mpr f),fun e f => d e ((third e).mpr f)⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨a,b,fun e f => c e ((half e).mp f),fun e f => d e ((third e).mp f)⟩

theorem layers_sound {F : Nat → Prop}
    (turn : ∀ x, P < x → (F x ↔ Free 1 4 F x))
    (h : ∀ x, P < x → x < N → Mask x → ¬F x)
    (pre : ∀ i, P < 3*i → i ≤ P → (t i=true ↔ F i)) (size : 5 ≤ P)
    (floor : P < 3*x) (lt : x < N) (hi : x ≤ 6*P) (steps : depth P x ≤ k) :
    layer P t k x = true ↔ F x := by
  induction k generalizing x with
  | zero =>
    simp only [layer]
    split
    · exact pre _ floor (by assumption)
    have m : Mask x := by
      apply Classical.byContradiction
      intro a
      exact Nat.not_lt_of_ge steps (depth_pos (by omega) a)
    exact iff_of_false (by decide) (h x (by omega) lt m)
  | succ k ih =>
    simp only [layer]
    split
    · exact pre _ floor (by assumption)
    split
    · rename_i m
      exact iff_of_false (by decide) (h x (by omega) lt m)
    rename_i a
    apply allowed_turn (turn x (by omega))
    intro y edge
    have := edge.lower (by omega)
    have := decrease (by omega) hi a edge
    exact ih (edge.margin size (by omega)) (by omega) (by omega) (by omega)

theorem allowed_iff (lo : 4 ≤ x) (agree : ∀ y, Child x y → (t y=true ↔ Z y)) :
    allowed t x = true ↔ Z x :=
  allowed_turn (RayCode14.updated lo (value_eq 1 4 x)) agree

theorem Gap.layer_correct (h : Gap P N) (pre : Band P t) (size : 5 ≤ P)
    (floor : P < 3*x) (lt : x < N) (hi : x ≤ 6*P) (steps : depth P x ≤ k) :
    layer P t k x = true ↔ Z x :=
  layers_sound (fun x _ => RayCode14.updated (by omega) (value_eq 1 4 x))
    (fun x lo u m z => h x lo u ⟨z,m⟩) pre size floor lt hi steps

/-- The unmasked read uses the five previous layers, so it can
detect a first exception at x itself. -/
theorem Gap.forecast (h : Gap P x) (pre : Band P t) (size : 5 ≤ P)
    (lo : P < x) (hi : x ≤ 6*P) :
    allowed (layer P t 5) x = true ↔ Z x := by
  apply allowed_iff (by omega)
  intro y edge
  have lt := edge.lower (by omega)
  exact h.layer_correct pre size (edge.margin size lo) lt (by omega) (depth_le _ _)

end IMark.Long.Rank.Phase14.Exit
