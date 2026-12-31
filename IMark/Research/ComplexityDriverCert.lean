import IMark.Research.ComplexityDriverProof

/-!
# A finite congruence for checking proposed Grundy automata

For a candidate value automaton, the required data at n consist of its
states at the last w+1 indices, its states at each division quotient,
the corresponding remainders, and min(n,w). Equality of these data is
preserved by appending a base-b digit. The mex equation and the true
division inputs can both be tested using these data.
-/

namespace IMark.Driven

/-- A proposed full-value automaton, with a state for the empty word.
The verifier will check that an initial zero leaves this state fixed. -/
structure Candidate (b M : Nat) where
  start : Fin M
  step : Fin M → Fin b → Fin M
  label : Fin M → Nat

namespace Candidate

variable {b M m n d i : Nat}

def fromTables (start : Fin M) (next : Vector (Vector (Fin M) b) M)
    (labels : Vector Nat M) : Candidate b M where
  start := start
  step q a := next[q.val][a.val]
  label q := labels[q.val]

variable (C : Candidate b M) (hb : 1 < b)

def run (n : Nat) : Fin M :=
  if n = 0 then C.start
  else C.step (run (n/b)) ⟨n%b,Nat.mod_lt _ (by omega)⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hb

def val (n : Nat) := C.label (C.run hb n)

def Leading : Prop := C.step C.start ⟨0,by omega⟩ = C.start

instance : Decidable (C.Leading hb) := by unfold Leading; infer_instance

theorem advance (h : C.Leading hb) (n : Nat) (a : Fin b) :
    C.run hb (b*n+a.val) = C.step (C.run hb n) a := by
  by_cases hn : b*n+a.val = 0
  · have := Nat.le_mul_of_pos_left n (by omega : 0 < b)
    have he : a = ⟨0,by omega⟩ := Fin.ext (by change a.val = 0; omega)
    rw [hn, show n = 0 by omega, run, ite_eq_left rfl, he]
    exact h.symm
  rw [run, ite_eq_right hn]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt a.isLt,
      Nat.zero_add]
  · apply Fin.ext
    simp only [Nat.add_comm (b*n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

variable (R : Rules)

/-- Same elementary facts needed for the local game equation. -/
def Similar (m n : Nat) : Prop :=
  min m R.w = min n R.w ∧
  (∀ i ≤ R.w, C.run hb (m-i) = C.run hb (n-i)) ∧
  ∀ d ∈ R.D, m%d = n%d ∧ C.run hb (m/d) = C.run hb (n/d)

instance : Decidable (C.Similar hb R m n) := by unfold Similar; infer_instance

theorem refl (n : Nat) : C.Similar hb R n n :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => ⟨rfl,rfl⟩⟩

theorem trans {q : Nat} (h : C.Similar hb R m n) (g : C.Similar hb R n q) :
    C.Similar hb R m q :=
  ⟨h.1.trans g.1, fun i hi => (h.2.1 i hi).trans (g.2.1 i hi), fun d hd =>
    ⟨(h.2.2 d hd).1.trans (g.2.2 d hd).1, (h.2.2 d hd).2.trans (g.2.2 d hd).2⟩⟩

/-- Appending a digit can require a borrow when reading an earlier entry.
The earlier index in the parent is no further back than the original one. -/
private theorem borrow (a : Fin b) (i : Nat) :
    ∃ k ≤ i, i ≤ b*k+a.val ∧ b*k+a.val-i < b := by
  let r := i+(b-1-a.val)
  have := a.isLt
  refine ⟨r/b, ?_, ?_⟩
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b), Nat.succ_mul]
    have := Nat.le_mul_of_pos_right i (by omega : 0 < b)
    unfold r
    omega
  · have h := Nat.div_add_mod r b
    have h' := Nat.mod_lt r (by omega : 0 < b)
    unfold r at *
    omega

private theorem lag (h₀ : C.Leading hb) (h : C.Similar hb R m n) (a : Fin b)
    (hi : i ≤ R.w) :
    C.run hb (b*m+a.val-i) = C.run hb (b*n+a.val-i) := by
  obtain ⟨k,hk,hl,hu⟩ := borrow a i
  have := h.1
  by_cases hm : k ≤ m
  · have hn : k ≤ n := by omega
    let r : Fin b := ⟨b*k+a.val-i,hu⟩
    have e (t : Nat) (ht : k ≤ t) : b*t+a.val-i = b*(t-k)+r.val := by
      have hle := Nat.mul_le_mul_left b ht
      rw [Nat.mul_sub]
      change b*t+a.val-i = b*t-b*k+(b*k+a.val-i)
      omega
    rw [e m hm, e n hn, C.advance hb h₀, C.advance hb h₀, h.2.1 k (by omega)]
  · have e (t : Nat) (ht : t < k) : b*t+a.val-i = 0 := by
      have hle := Nat.mul_le_mul_left b (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hle
      omega
    rw [e m (by omega), e n (by omega)]

private theorem division (a : Fin b) (hd : 0 < d) (n : Nat) :
    (b*n+a.val)%d = (b*(n%d)+a.val)%d ∧
    (b*n+a.val)/d = b*(n/d)+(b*(n%d)+a.val)/d ∧
    (b*(n%d)+a.val)/d < b := by
  have he : b*n+a.val = b*(n%d)+a.val+d*(b*(n/d)) := by
    have h := congrArg (b * ·) (Nat.div_add_mod n d)
    rw [Nat.mul_add, Nat.mul_left_comm b d] at h
    omega
  rw [he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd,
    Nat.div_lt_iff_lt_mul hd]
  have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (Nat.mod_lt n hd))
  rw [Nat.mul_succ] at h
  omega

/-- Equality of the finite data is preserved by every digit extension. -/
theorem extend (h₀ : C.Leading hb) (h : C.Similar hb R m n) (a : Fin b) :
    C.Similar hb R (b*m+a.val) (b*n+a.val) := by
  refine ⟨?_,fun _ hi => C.lag hb R h₀ h a hi,?_⟩
  · have := h.1
    by_cases he : m = n
    · rw [he]
    have hm := Nat.le_mul_of_pos_left m (by omega : 0 < b)
    have hn := Nat.le_mul_of_pos_left n (by omega : 0 < b)
    omega
  · intro d hd
    obtain ⟨hr,hq⟩ := h.2.2 d hd
    have hpos : 0 < d := Nat.lt_trans Nat.zero_lt_one (R.divs d hd)
    obtain ⟨e₁,e₂,_⟩ := division a hpos m
    obtain ⟨f₁,f₂,fh⟩ := division a hpos n
    rw [e₁,f₁,e₂,f₂,hr]
    let r : Fin b := ⟨_,fh⟩
    exact ⟨rfl,(C.advance hb h₀ (m/d) r).trans
      ((congrArg (fun z => C.step z r) hq).trans (C.advance hb h₀ (n/d) r).symm)⟩

private theorem filtered {S : List Nat} {f g : Nat → Option Nat}
    (h : ∀ s ∈ S, f s = g s) : S.filterMap f = S.filterMap g := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h s (by simp),
      ih fun j hj => h j (by simp [hj])]

def divisionInputs (n : Nat) := (divisions R.D n).map (C.val hb)

theorem same_inputs (h : C.Similar hb R m n) :
    C.divisionInputs hb R m = C.divisionInputs hb R n := by
  unfold divisionInputs divisions
  rw [List.map_filterMap, List.map_filterMap]
  apply filtered
  intro d hd
  have hw := R.positive
  have hm := h.1
  obtain ⟨hr,hq⟩ := h.2.2 d hd
  have hp : 0 < m ↔ 0 < n := by omega
  simp only [hp,Nat.dvd_iff_mod_eq_zero,hr]
  split <;> simp [val,hq]

theorem same_moves (h : C.Similar hb R m n) :
    (R.moves m).map (C.val hb) = (R.moves n).map (C.val hb) := by
  unfold Rules.moves
  rw [List.map_append, List.map_append, List.map_filterMap, List.map_filterMap]
  congr 1
  · apply filtered
    intro s hs
    have hm := h.1
    have hs' := (R.steps_le _ hs).2
    have hp : s ≤ m ↔ s ≤ n := by omega
    simp only [hp]
    split <;> simp [val,h.2.1 s hs']
  · exact C.same_inputs hb R h

theorem same_val (h : C.Similar hb R m n) : C.val hb m = C.val hb n :=
  congrArg C.label (h.2.1 0 (Nat.zero_le _))

end Candidate

end IMark.Driven
