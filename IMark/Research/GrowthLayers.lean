import IMark.Research.ComplexityDriverGame

/-!
# An exact layer criterion for arbitrary finite i-Mark rules

Every layer is a Boolean recurrence, driven by the true game. Lower
levels are sufficient to determine whether a given level is blocked.
Conversely, even a completely arbitrary initial Boolean window can be
realized in a legal mex trajectory after a delay of two windows. For
levels below the number of subtraction moves, one window suffices.
-/

namespace IMark.Driven.Rules

variable (R : Rules) {j a b m c : Nat} {p q B : Nat → Bool} {f g : Nat → Nat}

def Tracks (a : Nat) (B p : Nat → Bool) : Prop :=
  ∀ m, a+R.w ≤ m → p m = !(B m || R.S.any fun s => p (m-s))

def Sync (c : Nat) (B : Nat → Bool) : Prop :=
  ∀ a p q, R.Tracks a B p → R.Tracks a B q → ∀ m, a+c ≤ m → p m = q m

def block (j m : Nat) := decide (R.value m < j ∨ j ∈ R.inputs m)

def levels := R.S.length + R.D.length

theorem levels_pos : 0 < R.levels :=
  Nat.lt_of_lt_of_le (List.length_pos_of_mem R.largest) (Nat.le_add_right _ _)

def bit (j : Nat) (f : Nat → Nat) (m : Nat) := decide (f m = j)

def Below (j x y : Nat) := ∀ i, i < j → (x = i ↔ y = i)

private theorem Below.lt {x y : Nat} (h : Below j x y) : x < j ↔ y < j := by
  constructor
  · intro h'
    have := (h x h').mp rfl
    omega
  · intro h'
    have := (h y h').mpr rfl
    omega

private theorem mex_below {X Y : List Nat} (h : ∀ i, i < j → (i ∈ X ↔ i ∈ Y)) :
    Below j (mex X) (mex Y) := by
  intro k hk
  have lo : mex X < j → mex Y ≤ mex X := by
    intro hx
    exact Nat.le_of_not_lt fun lt => mex_not_mem X ((h _ hx).mpr (mem_of_lt_mex lt))
  have hi : mex Y < j → mex X ≤ mex Y := by
    intro hy
    exact Nat.le_of_not_lt fun lt => mex_not_mem Y ((h _ hy).mp (mem_of_lt_mex lt))
  constructor <;> intro e <;> omega

private theorem advance (hf : R.Follows a f) (hm : a+R.w ≤ m)
    (h : ∀ s ∈ R.S, Below j (f (m-s)) (R.value (m-s))) :
    Below j (f m) (R.value m) := by
  rw [hf m hm,(R.true_legal a).1 m hm]
  apply mex_below
  intro i hi
  simp only [List.mem_append,List.mem_map]
  apply or_congr_left
  constructor
  · rintro ⟨s,hs,e⟩
    exact ⟨s,hs,(h _ hs _ hi).mp e⟩
  rintro ⟨s,hs,e⟩
  exact ⟨s,hs,(h _ hs _ hi).mpr e⟩

private theorem mex_hit (X : List Nat) : mex X = j ↔ ¬ mex X < j ∧ j ∉ X := by
  constructor
  · intro e
    exact ⟨by omega,by rw [← e]; exact mex_not_mem _⟩
  rintro ⟨h,he⟩
  have : ¬ j < mex X := fun k => he (mem_of_lt_mex k)
  omega

private theorem bit_step (hf : R.Follows a f) (hm : a+R.w ≤ m)
    (h : Below j (f m) (R.value m)) :
    bit j f m = !(R.block j m || R.S.any fun s => bit j f (m-s)) := by
  apply Bool.eq_iff_iff.mpr
  have below := h.lt
  rw [hf m hm] at below
  simp only [bit,block,hf m hm,decide_eq_true_eq,mex_hit,below,List.mem_append,List.mem_map,
    Bool.not_eq_true',Bool.eq_false_iff]
  grind

private theorem propagate (hf : R.Follows a f) (hab : a ≤ b)
    (h : ∀ n, b ≤ n → Below j (f n) (R.value n)) :
    R.Tracks b (R.block j) (bit j f) :=
  fun n hn => R.bit_step hf (by omega) (h n (by omega))

private def seed (j : Nat) (p : Nat → Bool) (n : Nat) :=
  if R.value n < j then R.value n else if p n then j else j+1

private def lift (a j : Nat) (p : Nat → Bool) := R.raw (a+R.w) (R.seed j p)

private theorem lift_follows (a j : Nat) (p : Nat → Bool) :
    R.Follows (a+R.w) (R.lift a j p) := R.raw_follows _ _

private theorem lift_bit (hp : R.Tracks a (R.block j) p) (hm : a+R.w ≤ m) :
    Below j (R.lift a j p m) (R.value m) ∧ bit j (R.lift a j p) m = p m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases high : a+R.w+R.w ≤ m
    · have prev (s : Nat) (hs : s ∈ R.S) := by
        obtain ⟨_,_⟩ := R.steps_le s hs
        exact ih (m-s) (by omega) (by omega)
      have hf := R.lift_follows a j p
      have h := R.advance hf high (fun s hs => (prev s hs).1)
      have eq : R.S.any (fun s => bit j (R.lift a j p) (m-s)) = R.S.any (fun s => p (m-s)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨s,hs,e⟩
          exact ⟨s,hs,(prev s hs).2.symm.trans e⟩
        rintro ⟨s,hs,e⟩
        exact ⟨s,hs,(prev s hs).2.trans e⟩
      exact ⟨h,by rw [R.bit_step hf high h,eq,← hp m hm]⟩
    unfold bit lift
    rw [R.raw_seed _ (by omega),seed]
    by_cases low : R.value m < j
    · have e : p m = false := by rw [hp m hm]; simp [block,low]
      rw [ite_eq_left low,e]
      exact ⟨fun _ _ => Iff.rfl,by simp [show R.value m ≠ j by omega]⟩
    rw [ite_eq_right low]
    cases e : p m <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      exact ⟨fun _ _ => by omega, by simp⟩

/-- All Boolean layers, including arbitrary binary initial guesses, are necessary. -/
theorem to_layer (h : R.PaperBound c) (j : Nat) : R.Sync (2*R.w+c) (R.block j) := by
  intro a p q hp hq n hn
  have ep := (R.lift_bit hp (m := n) (by omega)).2
  have eq := (R.lift_bit hq (m := n) (by omega)).2
  have e := R.tail h (R.restart (R.lift_follows a j p)) (R.restart (R.lift_follows a j q))
    (m := n) (by omega)
  rw [← ep,← eq,bit,bit,e]

private theorem low_legal (a : Nat) (hj : j < R.S.length) (p : Nat → Bool) :
    R.Legal (a+R.w) (R.lift a j p) := by
  refine ⟨R.lift_follows _ _ _,?_⟩
  intro n lo hi
  rw [lift,R.raw_seed _ hi,seed,R.all_moves (by omega),List.length_append,List.length_map]
  split <;> (try split) <;> omega

/-- Low layers need only one discarded window, including the outcome test. -/
theorem to_low_layer (h : R.PaperBound c) (hj : j < R.S.length) :
    R.Sync (R.w+c) (R.block j) := by
  intro a p q hp hq n hn
  have ep := (R.lift_bit hp (m := n) (by omega)).2
  have eq := (R.lift_bit hq (m := n) (by omega)).2
  have e := R.tail h (R.low_legal a hj p) (R.low_legal a hj q) (m := n) (by omega)
  rw [← ep,← eq,bit,bit,e]

/-- Add the delays of levels strictly below the specified threshold. -/
def accumulated (delay : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => accumulated delay j + delay j

theorem covers (delay : Nat → Nat)
    (tests : ∀ i, i < j → R.Sync (delay i) (R.block i)) (hf : R.Follows a f)
    (hm : a+accumulated delay j ≤ m) :
    Below j (f m) (R.value m) := by
  induction j generalizing m with
  | zero => intro i hi; omega
  | succ j ih =>
    rw [accumulated] at hm
    have lo := fun n hn => ih (m := n) (fun i hi => tests i (by omega)) hn
    have same : ∀ n, a+accumulated delay j ≤ n → Below j (R.value n) (R.value n) :=
      fun _ _ _ _ => Iff.rfl
    have hit := tests j (by omega) (a+accumulated delay j) _ _
      (R.propagate hf (by omega) lo)
      (R.propagate (R.true_legal a).1 (by omega) same) m (by omega)
    intro i hi
    by_cases e : i = j
    · subst i
      simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp hit
    exact lo m (by omega) i (by omega)

private theorem finish (hf : R.Legal a f) (hm : a ≤ m)
    (h : Below R.levels (f m) (R.value m)) : f m = R.value m := by
  have h₁ : f m < R.levels+1 := R.digit_lt hf hm
  have h₂ : R.value m < R.levels+1 := R.digit_lt (R.true_legal a) hm
  by_cases lo : f m < R.levels
  · exact ((h _ lo).mp rfl).symm
  by_cases hi : R.value m < R.levels
  · exact (h _ hi).mpr rfl
  omega

/-- A quantitative sufficient condition allowing separate delays per layer. -/
theorem bound_of_delays (delay : Nat → Nat)
    (tests : ∀ j, j < R.levels → R.Sync (delay j) (R.block j)) :
    R.PaperBound (max R.w (accumulated delay R.levels)) := by
  refine ⟨by omega,?_⟩
  intro a f g hf hg n hn _
  have h (s : Nat → Nat) (hs : R.Legal a s) : s n = R.value n :=
    R.finish hs (by omega) (R.covers delay tests hs.1 (by omega))
  exact (h f hf).trans (h g hg).symm

theorem of_layers (hc : R.w ≤ c) (tests : ∀ j, j < R.levels → R.Sync c (R.block j)) :
    R.PaperBound (R.levels*c) := by
  have sum (n : Nat) : accumulated (fun _ => c) n = n*c := by
    induction n with
    | zero => simp [accumulated]
    | succ n ih => rw [accumulated,ih,Nat.succ_mul]
  have h := R.bound_of_delays (fun _ => c) tests
  rwa [sum,Nat.max_eq_right (Nat.le_trans hc (Nat.le_mul_of_pos_left _ R.levels_pos))] at h

/-- For all finite subtraction and division sets, simultaneous uniform
synchronization of the Boolean levels is necessary and sufficient. -/
theorem layers_iff : (∃ c, R.PaperBound c) ↔
    ∃ c, R.w ≤ c ∧ ∀ j, j < R.levels → R.Sync c (R.block j) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨2*R.w+c,by omega,fun j _ => R.to_layer hc j⟩
  rintro ⟨c,le,t⟩
  exact ⟨_,R.of_layers le t⟩

/-- Each fixed pair of legal guesses eventually agrees. -/
def Pointwise :=
  ∀ a f g, R.Legal a f → R.Legal a g → ∃ b, ∀ m, b ≤ m → f m = g m

def Eventual (B : Nat → Bool) :=
  ∀ a p q, R.Tracks a B p → R.Tracks a B q → ∃ b, ∀ m, b ≤ m → p m = q m

theorem eventual_of_pointwise (h : R.Pointwise) (j : Nat) : R.Eventual (R.block j) := by
  intro a p q hp hq
  obtain ⟨b,e⟩ := h _ _ _ (R.restart (R.lift_follows a j p)) (R.restart (R.lift_follows a j q))
  refine ⟨max b (a+R.w),?_⟩
  intro n hn
  have ep := (R.lift_bit hp (m := n) (by omega)).2
  have eq := (R.lift_bit hq (m := n) (by omega)).2
  rw [← ep,← eq,bit,bit,e n (by omega)]

theorem eventual_cover (tests : ∀ i, i < j → R.Eventual (R.block i))
    (hf : R.Follows a f) :
    ∃ b, a ≤ b ∧ ∀ n, b ≤ n → Below j (f n) (R.value n) := by
  induction j with
  | zero => exact ⟨a,Nat.le_refl _,fun _ _ _ _ => by omega⟩
  | succ j ih =>
    obtain ⟨b,le,lo⟩ := ih (fun i hi => tests i (by omega))
    have same : ∀ n, b ≤ n → Below j (R.value n) (R.value n) := fun _ _ _ _ => Iff.rfl
    obtain ⟨d,hit⟩ := tests j (by omega) b _ _
      (R.propagate hf le lo) (R.propagate (R.true_legal a).1 le same)
    refine ⟨max b d,by omega,?_⟩
    intro n hn i hi
    by_cases e : i = j
    · subst i
      simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp (hit n (by omega))
    exact lo n (by omega) i (by omega)

/-- Pointwise convergence has its own analogous characterization, with
a cutoff depending on the chosen start and guesses. -/
theorem pointwise_iff : R.Pointwise ↔ ∀ j, j < R.levels → R.Eventual (R.block j) := by
  constructor
  · exact fun h j _ => R.eventual_of_pointwise h j
  intro tests a f g hf hg
  obtain ⟨b,_,fs⟩ := R.eventual_cover tests hf.1
  obtain ⟨d,_,gs⟩ := R.eventual_cover tests hg.1
  refine ⟨max b d,?_⟩
  intro n hn
  exact (R.finish hf (by omega) (fs n (by omega))).trans
    (R.finish hg (by omega) (gs n (by omega))).symm

end IMark.Driven.Rules
