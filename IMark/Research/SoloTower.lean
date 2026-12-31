import IMark.Research.SoloMachine

/-!
# A second quotient layer for separation certificates

When a single divisor survives on a row, the lower layer can use that
same divisor in only one phase. Recording the next quotient history as
well restricts its input to a single phase modulo the square. A table
entry gives the two successor indices; all claimed links are checked.
-/

namespace IMark.Long.Scaling.Tower

open Machine

variable {u v d r x y k t m : Nat} {U L B : Nat → Bool}

abbrev Node := Nat × Nat × Nat × Nat × Nat
/-- Blocks of 32 entries allow shallow kernel lookups. Soundness does
not require any assumption about the number or size of the blocks. -/
abbrev Book := List (List (Node × Nat × Nat))

def advance (u v d r : Nat) (b : Bool) (s : Node) : Node :=
  let (phase, child, low, p, q) := s
  let active := phase%d == r%d
  let child' := if active then push u v b child else child
  let low' := push u v (active && child'.testBit 0) low
  ((phase+1)%(d*d), child', low', many u v d (low'.testBit 0) p,
    many u v d (low'.testBit 0) q)

private def points (book : Book) (i : Nat) (s : Node) : Bool :=
  match book[i/32]?.bind (fun line => line[i%32]?) with
  | none => false
  | some a => a.1 == s

def check (u v d r x y : Nat) (book : Book) : Bool :=
  points book 0 (0,0,0,x,y) &&
  book.all fun line => line.all fun a =>
    let s := a.1
    s.2.2.2.1 != s.2.2.2.2 && points book a.2.1 (advance u v d r false s) &&
      (s.1 != r || points book a.2.2 (advance u v d r true s))

private def In (s : Node) (book : Book) : Prop :=
  ∃ line ∈ book, ∃ l h, (s,l,h) ∈ line

private theorem member {book : Book} {i : Nat} {s : Node} (hp : points book i s = true) :
    In s book := by
  unfold points at hp
  split at hp
  · contradiction
  rename_i e he
  obtain ⟨a, l, h⟩ := e
  have ha : a = s := beq_iff_eq.mp hp
  subst a
  obtain ⟨line, hi, he⟩ := Option.bind_eq_some_iff.mp he
  exact ⟨line, List.mem_of_getElem? hi, l, h, List.mem_of_getElem? he⟩

def index (d r t : Nat) := (t+d-1-r%d)/d

private theorem clock (hd : d = 2 ∨ d = 3) (r t : Nat) :
    (t%(d*d))%d = t%d ∧
    index d r (t+1) = (if t%d = r%d then index d r t + 1 else index d r t) ∧
    (t%d = r%d → t = r%d + d*index d r t) := by
  unfold index
  rcases hd with rfl | rfl <;> split <;> omega

private def node (u v d r x y : Nat) (U L B : Nat → Bool) (t : Nat) : Node :=
  (t%(d*d), run u v B 0 (index d r t), run u v L 0 t,
    run u v U x (d*t), run u v U y (d*t))

private theorem node_step (hd : d = 2 ∨ d = 3)
    (hu : ∀ t, U (d*t) = bits u v L 0 t) (hf : ∀ t, ¬ d ∣ t → U t = false)
    (hl : ∀ t, L t = if t%d = r%d then bits u v B 0 (index d r t) else false)
    (x y t : Nat) :
    node u v d r x y U L B (t+1) =
      advance u v d r (decide (t%d = r%d) && B (index d r t)) (node u v d r x y U L B t) := by
  obtain ⟨hmod, hi, _⟩ := clock hd r t
  unfold node advance
  rw [run_jump hd hu hf, run_jump hd hu hf, hi]
  simp only [hmod, bits, run, Nat.mod_add_mod, hl t]
  by_cases h : t%d = r%d
  · simp [h, run]
  have hn : (t%d == r%d) = false := Bool.eq_false_iff.mpr fun he => h (beq_iff_eq.mp he)
  simp [h, hn]

theorem obstruct {book : Book} (hu : 0 < u) (hv : u < v) (hd : d = 2 ∨ d = 3)
    (hc : check u v d r x y book = true)
    (hU : ∀ t, U (d*t) = bits u v L 0 t) (hf : ∀ t, ¬ d ∣ t → U t = false)
    (hl : ∀ t, L t = if t%d = r%d then bits u v B 0 (index d r t) else false)
    (hb : ∀ t, t%d = r%d → B (index d r t) = true → t%(d*d) = r)
    (c : Nat) : ¬ Rank.Sync u v c U := by
  intro hs
  simp only [check, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    Bool.or_eq_true_iff] at hc
  have h (t : Nat) : In (node u v d r x y U L B t) book := by
    induction t with
    | zero =>
      have hi : index d r 0 = 0 := by unfold index; rcases hd with rfl | rfl <;> omega
      simpa only [node, hi, Nat.mul_zero, Nat.zero_mod, run] using member hc.1
    | succ t ih =>
      obtain ⟨line,hl',i,j,hij⟩ := ih
      obtain ⟨⟨_,h₀⟩,h₁⟩ := hc.2 _ hl' _ hij
      rw [node_step hd hU hf hl]
      cases he : (decide (t%d = r%d) && B (index d r t)) with
      | false => exact member h₀
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        exact member (h₁.resolve_left (fun hn => hn (hb _ he.1 he.2)))
  obtain ⟨_, hl', _, _, ht⟩ := h (c+v)
  have hne := (hc.2 _ hl' _ ht).1.1
  exact hne (common hu hv hs (by rcases hd with rfl | rfl <;> omega) x y)

end IMark.Long.Scaling.Tower
