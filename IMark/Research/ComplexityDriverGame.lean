import IMark.Research.ComplexityDriver
import IMark.Research.ResidueFamily

/-!
# Finite i-Mark rules as a stream of memory transformations

The subtraction list is finite and nonempty, with positive entries and
maximum w. Exact divisors may be any finite list of integers at least 2.
For a finite set, take a list enumerating it without repetitions. A legal
initial window follows the convention of Nivasch–Rubinstein, §2. All
division followers always carry their actual game values.

The proof quantifies over arbitrary entering memories at the automaton
level. After w updates the entire memory consists of legal guesses. This
is what allows both implications of the synchronization criterion.
-/

namespace IMark.Driven

open IMark.Long.Complexity

structure Rules where
  S : List Nat
  D : List Nat
  w : Nat
  positive : 0 < w
  largest : w ∈ S
  steps_le : ∀ s ∈ S, 0 < s ∧ s ≤ w
  divs : ∀ d ∈ D, 1 < d

namespace Rules

variable (R : Rules) {a c n m q t i : Nat} {f g : Nat → Nat}

/-- All legal moves, including the short initial heaps. -/
def moves (m : Nat) : List Nat :=
  (R.S.filterMap fun s => if 0 < s ∧ s ≤ m then some (m-s) else none) ++ divisions R.D m

theorem smaller (h : q ∈ R.moves m) : q < m := by
  rcases List.mem_append.mp h with hs | hd
  · obtain ⟨s,_,he⟩ := List.mem_filterMap.mp hs
    split at he
    · simp only [Option.some.injEq] at he
      omega
    · contradiction
  · obtain ⟨d,_,hd',hm,_,rfl⟩ := mem_divisions.mp hd
    exact Nat.div_lt_self hm hd'

theorem all_moves (hm : R.w ≤ m) :
    R.moves m = R.S.map (fun s => m-s) ++ divisions R.D m := by
  have aux (S : List Nat) (h : ∀ s ∈ S, 0 < s ∧ s ≤ m) :
      (S.filterMap fun s => if 0 < s ∧ s ≤ m then some (m-s) else none)
      = S.map (fun s => m-s) := by
    induction S with
    | nil => rfl
    | cons s S ih =>
      simp only [List.filterMap_cons, ite_eq_left (h s (by simp)), List.map_cons]
      exact congrArg (List.cons _) (ih fun j hj => h j (by simp [hj]))
  unfold moves
  rw [aux R.S (fun s hs => ⟨(R.steps_le s hs).1, Nat.le_trans (R.steps_le s hs).2 hm⟩)]

def value (m : Nat) : Nat :=
  mex ((R.moves m).attach.map fun q => value q.val)
termination_by m
decreasing_by exact R.smaller q.property

theorem value_eq (m : Nat) : R.value m = mex ((R.moves m).map R.value) := by
  rw [value]
  simp

/-- True division inputs in the order of the supplied divisors. -/
def inputs (m : Nat) : List Nat := (divisions R.D m).map R.value

def Follows (a : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, a+R.w ≤ m → f m = mex (R.S.map (fun s => f (m-s)) ++ R.inputs m)

def Legal (a : Nat) (f : Nat → Nat) : Prop :=
  R.Follows a f ∧ ∀ m, a ≤ m → m < a+R.w → f m ≤ (R.moves m).length

def PaperBound (c : Nat) : Prop :=
  R.w ≤ c ∧ ∀ a f g, R.Legal a f → R.Legal a g →
    ∀ m, a+c ≤ m → m < a+c+R.w → f m = g m

private theorem mex_le (xs : List Nat) : mex xs ≤ xs.length := by
  have sub : List.range (mex xs) ⊆ xs := fun _ h => mem_of_lt_mex (List.mem_range.mp h)
  simpa using List.nodup_range.length_le_of_subset sub

theorem true_legal (a : Nat) : R.Legal a R.value := by
  constructor
  · intro m hm
    rw [value_eq, R.all_moves (by omega)]
    simp [inputs, Function.comp_def]
  · intro m _ _
    rw [value_eq]
    simpa using mex_le ((R.moves m).map R.value)

theorem tail (h : R.PaperBound c) (hf : R.Legal a f) (hg : R.Legal a g)
    (hm : a+c ≤ m) : f m = g m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hs : m < a+c+R.w
    · exact h.2 _ _ _ hf hg m hm hs
    rw [hf.1 m (by omega), hg.1 m (by omega)]
    have eq : R.S.map (fun s => f (m-s)) = R.S.map (fun s => g (m-s)) := by
      apply List.map_congr_left
      intro s h
      obtain ⟨_,_⟩ := R.steps_le s h
      exact ih (m-s) (by omega) (by omega)
    rw [eq]

theorem follows_le (hf : R.Follows a f) (hm : a+R.w ≤ m) :
    f m ≤ (R.moves m).length := by
  rw [hf m hm, R.all_moves (by omega)]
  simpa [inputs] using mex_le (R.S.map (fun s => f (m-s)) ++ R.inputs m)

theorem restart (hf : R.Follows a f) : R.Legal (a+R.w) f :=
  ⟨fun m hm => hf m (by omega), fun _ hm _ => R.follows_le hf hm⟩

/-- Arbitrary guesses prior to the first update. -/
def raw (a : Nat) (seed : Nat → Nat) (m : Nat) : Nat :=
  if a+R.w ≤ m then
    mex ((R.S.attach.map fun s => raw a seed (m-s.val)) ++ R.inputs m)
  else seed m
termination_by m
decreasing_by
  obtain ⟨_,_⟩ := R.steps_le s.val s.property
  omega

theorem raw_follows (a : Nat) (seed : Nat → Nat) : R.Follows a (R.raw a seed) := by
  intro m hm
  rw [raw, ite_eq_left hm]
  simp

theorem raw_seed (seed : Nat → Nat) (hm : m < a+R.w) : R.raw a seed m = seed m := by
  rw [raw, ite_eq_right (by omega)]

/-- The alphabet includes each possible mex value. -/
def radix : Nat := R.S.length + R.D.length + 1

theorem radix_pos : 0 < R.radix := Nat.succ_pos _

theorem moves_lt (m : Nat) : (R.moves m).length < R.radix := by
  unfold moves radix
  rw [List.length_append]
  exact Nat.lt_succ_of_le (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _))

theorem digit_lt (hf : R.Legal a f) (hm : a ≤ m) : f m < R.radix := by
  apply Nat.lt_of_le_of_lt _ (R.moves_lt m)
  by_cases h : m < a+R.w
  · exact hf.2 m hm h
  exact R.follows_le hf.1 (by omega)

/-! ## Finite memory -/

def memories : Nat := R.radix ^ R.w

private def read (B : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | j+1, x, i => if i = j then x%B else read B j (x/B) i

private theorem read_lt {B : Nat} (hb : 0 < B) (w x i : Nat) :
    read B w x i < B := by
  induction w generalizing x with
  | zero => exact hb
  | succ w ih =>
    rw [read]
    split
    · exact Nat.mod_lt _ hb
    · exact ih _

private theorem read_pack {B : Nat} (hf : ∀ i, f i < B) (hi : i < n) :
    read B n (pack B f n) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [read, pack]
    split
    · rename_i he
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf n), he]
    · have := hf n
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hf n), Nat.zero_add]
      exact ih (by omega)

private theorem pack_congr (B : Nat) (h : ∀ i < n, f i = g i) :
    pack B f n = pack B g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h n (by omega), ih (fun i hi => h i (by omega))]

/-- Decode a coordinate of an incoming memory. -/
def atDigit (x : Fin R.memories) (i : Nat) : Nat := read R.radix R.w x.val i

theorem atDigit_lt (x : Fin R.memories) (i : Nat) : R.atDigit x i < R.radix :=
  read_lt R.radix_pos _ _ _

/-- Pack a memory. Reduction modulo the radix makes this operation total
even for unverified automaton labels. It is inert on legal traces. -/
def encode (f : Nat → Nat) : Fin R.memories :=
  ⟨pack R.radix (fun i => f i % R.radix) R.w,
    pack_lt (fun _ => Nat.mod_lt _ R.radix_pos) _⟩

def frame (a : Nat) (f : Nat → Nat) := R.encode (fun i => f (a+i))

theorem encode_eq (h : ∀ i < R.w, f i = g i) : R.encode f = R.encode g := by
  apply Fin.ext
  exact pack_congr R.radix (fun i hi => congrArg (· % R.radix) (h i hi))

def Matches (a : Nat) (f : Nat → Nat) (x : Fin R.memories) : Prop :=
  ∀ i < R.w, R.atDigit x i = f (a+i)

theorem frame_matches (hf : ∀ m, a ≤ m → f m < R.radix) :
    R.Matches a f (R.frame a f) := by
  intro i hi
  have h := read_pack (f := fun i => f (a+i) % R.radix)
    (fun j => Nat.mod_lt _ R.radix_pos) hi
  exact h.trans (Nat.mod_eq_of_lt (hf _ (by omega)))

/-- Shift by one place, appending the mex with the supplied list of
division inputs. -/
def tick (letters : List Nat) : Endo R.memories := fun x =>
  R.encode fun i =>
    if i+1 < R.w then R.atDigit x (i+1)
    else mex (R.S.map (fun s => R.atDigit x (R.w-s)) ++ letters)

def update (m : Nat) : Endo R.memories := R.tick (R.inputs m)

theorem next_frame {x : Fin R.memories} (hf : R.Follows a f) (hn : a ≤ n)
    (hx : R.Matches n f x) : R.update (n+R.w) x = R.frame (n+1) f := by
  apply R.encode_eq
  intro i hi
  split
  · rename_i h
    rw [hx _ h, show n+(i+1) = n+1+i by omega]
  · have e : R.S.map (fun s => R.atDigit x (R.w-s)) =
        R.S.map (fun s => f (n+R.w-s)) := by
      apply List.map_congr_left
      intro s hs
      obtain ⟨_,h⟩ := R.steps_le s hs
      rw [hx _ (by omega), Nat.add_sub_assoc h]
    rw [e, show n+1+i = n+R.w by omega, hf _ (by omega)]

theorem steps_frame {x : Fin R.memories} (hf : R.Follows a f)
    (hb : ∀ m, a ≤ m → f m < R.radix) (hx : R.Matches a f x) (t : Nat) :
    steps R.update (a+R.w) (t+1) x = R.frame (a+t+1) f := by
  induction t with
  | zero => exact R.next_frame hf (Nat.le_refl _) hx
  | succ t ih =>
    rw [steps, Function.comp_apply, ih, show a+R.w+(t+1) = a+t+1+R.w by omega]
    exact R.next_frame hf (by omega : a ≤ a+t+1) (R.frame_matches fun m hm => hb m (by omega))

/-- Every entering memory can be realized by an unrestricted trace whose
digits are already in range and which becomes legal after w updates. -/
theorem realize (a : Nat) (x : Fin R.memories) :
    ∃ f, R.Follows a f ∧ (∀ m, a ≤ m → f m < R.radix) ∧ R.Matches a f x := by
  let seed := fun m => R.atDigit x (m-a)
  have hf := R.raw_follows a seed
  refine ⟨_,hf,?_,?_⟩
  · intro m _
    by_cases h : m < a+R.w
    · rw [R.raw_seed seed h]
      exact R.atDigit_lt x _
    exact Nat.lt_of_le_of_lt (R.follows_le hf (by omega)) (R.moves_lt m)
  · intro i hi
    rw [R.raw_seed seed (by omega : a+i < a+R.w)]
    simp [seed]

/-! ## Two implications with explicit lengths -/

/-- A convergence bound for legal windows merges arbitrary memories
after an additional w updates. -/
theorem reset_of_bound (h : R.PaperBound c) (hn : R.w ≤ n) :
    Reset R.update n (c+R.w) := by
  let a := n-R.w
  have e : a+R.w = n := Nat.sub_add_cancel hn
  let t := c+R.w-1
  have hw := R.positive
  have ht : t+1 = c+R.w := by unfold t; omega
  intro x y
  obtain ⟨f,hf,hf',hx⟩ := R.realize a x
  obtain ⟨g,hg,hg',hy⟩ := R.realize a y
  rw [← e, ← ht, R.steps_frame hf hf' hx t, R.steps_frame hg hg' hy t]
  apply R.encode_eq
  intro i _
  exact R.tail h (R.restart hf) (R.restart hg) (by omega)

/-- A uniform synchronization length for the update stream also works
as a paper bound, after enforcing the lower limit w. -/
theorem bound_of_reset (h : ∀ n, R.w ≤ n → Reset R.update n t) :
    R.PaperBound (max R.w t) := by
  refine ⟨Nat.le_max_left _ _,?_⟩
  intro a f g hf hg m hm he
  let j := max R.w t - 1
  have hw := R.positive
  have hj : j+1 = max R.w t := by unfold j; omega
  have hr : Reset R.update (a+R.w) (j+1) :=
    reset_inside (h (a+R.w) (by omega)) (Nat.le_refl _) (by omega)
  have eq := hr (R.frame a f) (R.frame a g)
  rw [R.steps_frame hf.1 (fun _ => R.digit_lt hf) (R.frame_matches fun _ => R.digit_lt hf),
    R.steps_frame hg.1 (fun _ => R.digit_lt hg) (R.frame_matches fun _ => R.digit_lt hg)] at eq
  let i := m-(a+j+1)
  have hi : i < R.w := by unfold i; omega
  have h₁ : R.Matches (a+j+1) f (R.frame (a+j+1) f) :=
    R.frame_matches fun _ h => R.digit_lt hf (by omega)
  have h₂ : R.Matches (a+j+1) g (R.frame (a+j+1) g) :=
    R.frame_matches fun _ h => R.digit_lt hg (by omega)
  rw [eq] at h₁
  have hh := (h₁ _ hi).symm.trans (h₂ _ hi)
  rwa [show a+j+1+i = m by unfold i; omega] at hh

/-- No regularity premise is needed for the game-to-stream reduction. -/
theorem uniform_iff : Uniform R.update ↔ ∃ c, R.PaperBound c := by
  constructor
  · rintro ⟨t,h⟩
    have := R.positive
    exact ⟨_,R.bound_of_reset fun n hn => h n (by omega)⟩
  · rintro ⟨c,h⟩
    refine ⟨R.w+(c+R.w),?_⟩
    intro n _
    exact reset_inside (R.reset_of_bound h (n := n+R.w) (by omega)) (by omega) (by omega)

end Rules

end IMark.Driven
