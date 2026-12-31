import IMark.Research.ComplexityDriverPowers

/-!
# Certifying a fixed convergence delay from a finite prefix

A local test MergeAt is finite and exactly captures all legal guesses.
A prefix of length L is closed if every history in the first bL places
already occurs in the first L. When L ≥ 2c+1, closure and success of
the first bL local tests imply the global bound c.

Induct on the starting heap. All necessary smaller convergence tests
are then available to propagate equal histories through the prefix
of the last heap, with its final digit omitted. Replace that prefix by
a smaller equivalent one. Appending the original last digit preserves
the division inputs and the seed ranges of the whole tested window.
-/

namespace IMark.Driven.Rules

variable (R : Rules) {b E c a n m L Z : Nat}

/-- Seed windows encoded by arbitrary memories, restricted at each
absolute position by the number of legal moves. -/
def Valid (a : Nat) (x : Fin R.memories) : Prop :=
  ∀ i < R.w, R.atDigit x i ≤ (R.moves (a+i)).length

instance (x : Fin R.memories) : Decidable (R.Valid a x) := by
  unfold Valid
  infer_instance

def MergeAt (c a : Nat) : Prop :=
  ∀ x y : Fin R.memories, R.Valid a x → R.Valid a y →
    steps R.update (a+R.w) c x = steps R.update (a+R.w) c y

instance : Decidable (R.MergeAt c a) := by unfold MergeAt; infer_instance

private theorem valid_frame {f : Nat → Nat} (h : R.Legal a f) :
    R.Valid a (R.frame a f) := by
  intro i hi
  rw [R.frame_matches (fun _ => R.digit_lt h) i hi]
  exact h.2 _ (by omega) (by omega)

private theorem valid_realize {x : Fin R.memories} (hx : R.Valid a x) :
    ∃ f, R.Legal a f ∧ R.Matches a f x := by
  obtain ⟨f,hf,_,he⟩ := R.realize a x
  refine ⟨f,⟨hf,?_⟩,he⟩
  intro m hm ht
  have h := hx (m-a) (by omega)
  rw [he _ (by omega),Nat.add_sub_of_le hm] at h
  exact h

private theorem next_valid {f : Nat → Nat} {x : Fin R.memories} (h : R.Legal a f)
    (he : R.Matches a f x) (hc : R.w ≤ c) :
    steps R.update (a+R.w) c x = R.frame (a+c) f := by
  have := R.positive
  have ht := R.steps_frame h.1 (fun _ => R.digit_lt h) he (c-1)
  rwa [Nat.add_assoc,show c-1+1 = c by omega] at ht

theorem merge_iff (hc : R.w ≤ c) : R.MergeAt c a ↔ R.AtStart c a := by
  constructor
  · intro h f g hf hg m hm ht
    have eq := h _ _ (R.valid_frame hf) (R.valid_frame hg)
    rw [R.next_valid hf (R.frame_matches fun _ => R.digit_lt hf) hc,
      R.next_valid hg (R.frame_matches fun _ => R.digit_lt hg) hc] at eq
    have h₁ : R.Matches (a+c) f (R.frame (a+c) f) :=
      R.frame_matches fun _ he => R.digit_lt hf (by omega)
    have h₂ : R.Matches (a+c) g (R.frame (a+c) g) :=
      R.frame_matches fun _ he => R.digit_lt hg (by omega)
    rw [eq] at h₁
    have he := (h₁ (m-(a+c)) (by omega)).symm.trans (h₂ _ (by omega))
    rwa [Nat.add_sub_of_le hm] at he
  · intro h x y hx hy
    obtain ⟨f,hf,he⟩ := R.valid_realize hx
    obtain ⟨g,hg,he'⟩ := R.valid_realize hy
    rw [R.next_valid hf he hc,R.next_valid hg he' hc]
    apply R.encode_eq
    intro i hi
    rw [h f g hf hg _ (by omega : a+c ≤ a+c+i) (by omega)]

/-- The same list-valued inputs preserve all seed ranges above w and
all c successive state transformations. -/
theorem move_test (hm : R.w ≤ m) (hn : R.w ≤ n)
    (he : ∀ i < c+R.w, R.inputs (m+i) = R.inputs (n+i))
    (h : R.MergeAt c m) : R.MergeAt c n := by
  have valid (x : Fin R.memories) (hx : R.Valid n x) : R.Valid m x := by
    intro i hi
    have ht := hx i hi
    have eq := congrArg List.length (he i (by omega))
    simp only [inputs,List.length_map] at eq
    rw [R.all_moves (by omega),List.length_append,List.length_map] at ht ⊢
    rwa [eq]
  have same (t : Nat) (ht : t ≤ c) (x : Fin R.memories) :
      steps R.update (m+R.w) t x = steps R.update (n+R.w) t x := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [steps,steps,Function.comp_apply,Function.comp_apply,ih (by omega)]
      unfold update
      rw [Nat.add_assoc m,Nat.add_assoc n,he (R.w+t) (by omega)]
  intro x y hx hy
  rw [← same c (Nat.le_refl _) x,← same c (Nat.le_refl _) y]
  exact h x y (valid x hx) (valid y hy)

/-- Every digit extension of a short representative has a short representative. -/
def Closed (b E c L : Nat) : Prop :=
  ∀ n < b*L, ∃ m < L, R.History b E c m n

instance : Decidable (R.History b E c m n) := by unfold History; infer_instance
instance : Decidable (R.Closed b E c L) := by unfold Closed; infer_instance

theorem compress (hb : 1 < b) (hd : R.Powers b E) (hl : 0 < L)
    (h : R.Closed b E c L) (hg : ∀ i ≤ Z, R.AtStart c i) (hn : n ≤ Z) :
    ∃ m < L, m ≤ n ∧ R.History b E c m n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn' : n < L
    · exact ⟨n,hn',Nat.le_refl _,(R.index_iff hb).mp rfl⟩
    have hlt := Nat.div_lt_self (by omega : 0 < n) hb
    obtain ⟨q,hq,hqn,he⟩ := ih (n/b) hlt (by omega)
    let a : Fin b := ⟨n%b,Nat.mod_lt _ (by omega)⟩
    have eq : b*(n/b)+a.val = n := Nat.div_add_mod _ _
    have ht := Nat.mul_le_mul_left b hqn
    have hs : b*q+a.val < b*L := by
      have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨m,hm,e⟩ := h _ hs
    have he' := R.history_step_local hb hd hg he a (by omega) (by omega)
    rw [eq] at he'
    exact ⟨m,hm,by omega,(R.index_iff hb).mp
      (((R.index_iff hb).mpr e).trans ((R.index_iff hb).mpr he'))⟩

/-- Finite inductive certificate for the exact proposed delay c. -/
theorem bound_of_closed (hb : 1 < b) (hd : R.Powers b E) (hc : R.w ≤ c)
    (hl : 2*c < L) (h : R.Closed b E c L) (ht : ∀ i < b*L, R.MergeAt c i) :
    R.PaperBound c := by
  refine ⟨hc,?_⟩
  intro a
  change R.AtStart c a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    apply (R.merge_iff hc).mp
    by_cases ha : a < b*L
    · exact ht a ha
    let n := a+c+R.w-1
    let p := n/b
    let d : Fin b := ⟨n%b,Nat.mod_lt _ (by omega)⟩
    have hw := R.positive
    have hn : a ≤ n ∧ n+1 = a+c+R.w := by unfold n; omega
    have he : b*p+d.val = n := Nat.div_add_mod _ _
    have hp : L ≤ p := Nat.le_div_iff_mul_le (by omega : 0 < b) |>.mpr
      (by rw [Nat.mul_comm]; omega)
    have h₁ := Nat.mul_le_mul_right L (show 2 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_right p (show 2 ≤ b by omega)
    have h₃ : p < a := by omega
    obtain ⟨q,hq,_,eq⟩ := R.compress hb hd (by omega) h
      (Z := p) (fun i hi => ih i (by omega)) (Nat.le_refl _)
    have hq' := eq.1
    have h₄ := Nat.mul_le_mul_right q (show 2 ≤ b by omega)
    have h₅ : b*q+d.val < b*L := by
      have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at this
      omega
    let s := b*q+d.val+1-(c+R.w)
    have hs : R.w ≤ s ∧ s < b*L ∧ s+c+R.w = b*q+d.val+1 := by unfold s; omega
    refine R.move_test hs.1 (by omega) ?_ (ht s hs.2.1)
    intro i hi
    have hi' := R.child_inputs hb hd eq d (by omega) (by omega)
      (t := c+R.w-1-i) (by omega)
    rwa [show b*q+d.val-(c+R.w-1-i) = s+i by omega,
      show b*p+d.val-(c+R.w-1-i) = a+i by omega] at hi'

end IMark.Driven.Rules
