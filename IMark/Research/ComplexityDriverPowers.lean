import IMark.Research.ComplexityDriverHistory
import IMark.Research.ComplexityDriverComplete

/-!
# A finite-certificate characterization for division powers of one base

For any finite subtraction set, if all divisors are positive powers of
a fixed integer b ≥ 2, uniform convergence implies b-automaticity of
the complete Grundy sequence. In this family uniform convergence is
therefore equivalent to existence of a finite accepting certificate.
Enumerating certificates gives a positive semidecision procedure.
No bound on the search in a negative instance follows from this theorem.

For related background on the role of common-base contractions see
arXiv:2612.17056. The proof below uses the i-Mark convergence hypothesis
to eliminate all subtraction dependencies before applying contraction.
-/

namespace IMark.Driven.Rules

open IMark.Long.Complexity

variable (R : Rules) {b E c m n : Nat}

private theorem same_pack {f g : Nat → Nat} {B : Nat}
    (h : ∀ i ≤ n, f i = g i) : pack B f (n+1) = pack B g (n+1) := by
  induction n with
  | zero => simp [pack,h 0 (Nat.le_refl _)]
  | succ n ih =>
    change f (n+1) + B*pack B f (n+1) = g (n+1) + B*pack B g (n+1)
    rw [h _ (Nat.le_refl _),ih fun i hi => h i (by omega)]

private def row (b c m j : Nat) : Nat :=
  pack R.radix (fun i => R.value (m/b^j-i)) (c+1)

private theorem bounded (m : Nat) : R.value m < R.radix :=
  R.digit_lt (R.true_legal 0) (Nat.zero_le m)

private theorem row_lt (b c m j : Nat) : R.row b c m j < R.radix^(c+1) :=
  pack_lt (fun _ => R.bounded _) _

/-- A bound on the number of states in the constructed value automaton. -/
def historyCount (b E c : Nat) : Nat :=
  (2*c+2) * (b^(E+1) * (R.radix^(c+1))^(E+1))

def index (hb : 1 < b) (E c m : Nat) : Fin (R.historyCount b E c) :=
  ⟨min m (2*c+1) + (2*c+2) *
    (m%b^(E+1) + b^(E+1) * pack (R.radix^(c+1)) (R.row b c m) (E+1)),
    pair_lt (by omega : min m (2*c+1) < 2*c+2)
      (pair_lt (Nat.mod_lt _ (Nat.pow_pos (by omega))) (pack_lt (R.row_lt b c m) _))⟩

theorem index_iff (hb : 1 < b) :
    R.index hb E c m = R.index hb E c n ↔ R.History b E c m n := by
  constructor
  · intro he
    obtain ⟨hs,h₁⟩ := pair_unique (by omega : min m (2*c+1) < 2*c+2)
      (by omega : min n (2*c+1) < 2*c+2) (congrArg Fin.val he)
    have hp : 0 < b^(E+1) := Nat.pow_pos (by omega)
    obtain ⟨hr,h₂⟩ := pair_unique (Nat.mod_lt m hp) (Nat.mod_lt n hp) h₁
    refine ⟨hs,hr,?_⟩
    intro j hj i hi
    have h := unpack (R.row_lt b c m) (R.row_lt b c n) h₂ j (by omega)
    unfold row at h
    exact unpack (fun _ => R.bounded _) (fun _ => R.bounded _) h i (by omega)
  · intro h
    have he : pack (R.radix^(c+1)) (R.row b c m) (E+1) =
        pack (R.radix^(c+1)) (R.row b c n) (E+1) := by
      apply same_pack
      intro j hj
      exact same_pack (h.2.2 j hj)
    apply Fin.ext
    simp only [index,h.1,h.2.1,he]

/-- The history transition is well-defined on the finite state codes.
Unreachable codes are assigned arbitrary representatives. -/
theorem automatic_of_bound (hb : 1 < b) (hd : R.Powers b E) (hc : R.PaperBound c) :
    ∃ C : Candidate b (R.historyCount b E c),
      C.Leading hb ∧ C.val hb = R.value ∧ ∀ q, C.label q < R.radix := by
  let f := R.index hb E c
  have pick (q : Fin (R.historyCount b E c)) : ∃ r, ∀ n, f n = q → f r = f n := by
    by_cases h : ∃ x, f x = q
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ he => hx.trans he.symm⟩
    · exact ⟨0,fun n he => False.elim (h ⟨n,he⟩)⟩
  let rep := fun q => Classical.choose (pick q)
  let C : Candidate b (R.historyCount b E c) :=
    ⟨f 0,fun q a => f (b*rep q+a.val),fun q => R.value (rep q)⟩
  have same (n : Nat) : R.History b E c (rep (f n)) n :=
    (R.index_iff hb).mp (Classical.choose_spec (pick (f n)) n rfl)
  have step (n : Nat) (a : Fin b) : C.step (f n) a = f (b*n+a.val) :=
    (R.index_iff hb).mpr (R.history_step hb hd hc (same n) a)
  have run (n : Nat) : C.run hb n = f n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n = 0
      · rw [hn,Candidate.run,ite_eq_left rfl]
      let a : Fin b := ⟨n%b,Nat.mod_lt _ (by omega)⟩
      rw [Candidate.run,ite_eq_right hn,ih (n/b) (Nat.div_lt_self (by omega) hb),step]
      exact congrArg f (Nat.div_add_mod n b)
  refine ⟨C,?_,?_,fun q => R.bounded (rep q)⟩
  · exact (step 0 ⟨0,by omega⟩).trans (congrArg f (by simp))
  · funext n
    rw [Candidate.val,run]
    exact R.history_value (same n)

private theorem finite_exponents (D : List Nat) (hd : ∀ d ∈ D, ∃ i, d = b^(i+1)) :
    ∃ E, ∀ d ∈ D, ∃ i ≤ E, d = b^(i+1) := by
  induction D with
  | nil => exact ⟨0,by simp⟩
  | cons d D ih =>
    obtain ⟨i,he⟩ := hd d (by simp)
    obtain ⟨E,hE⟩ := ih (fun j hj => hd j (by simp [hj]))
    refine ⟨max i E,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨i,Nat.le_max_left _ _,he⟩
    obtain ⟨j,hj,h'⟩ := hE t h
    exact ⟨j,by omega,h'⟩

/-- A positive certificate has only finite data and a Boolean test.
No automaticity assumption is needed in the forward direction. -/
theorem powers_iff_certificate (hb : 1 < b) (hd : ∀ d ∈ R.D, ∃ j, d = b^(j+1)) :
    (∃ c, R.PaperBound c) ↔
      ∃ (M : Nat) (C : Candidate b M) (L : Nat), C.verdict hb R L = some true := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨E,hE⟩ := finite_exponents R.D hd
    obtain ⟨C,h₀,hv,_⟩ := R.automatic_of_bound hb (E := E) hE hc
    obtain ⟨L,hL⟩ := (C.certificate_iff hb R).mpr ⟨h₀,hv⟩
    have he := ((C.source hb R L).decides R hb (C.reads hb R hL)).mpr ⟨c,hc⟩
    exact ⟨_,C,L,by rw [Candidate.verdict,ite_eq_left hL,he]⟩
  · rintro ⟨_,C,_,h⟩
    exact (C.sound hb R h).mp rfl

theorem single_divisor_iff (hb : 1 < b) (hd : R.D = [b]) :
    (∃ c, R.PaperBound c) ↔
      ∃ (M : Nat) (C : Candidate b M) (L : Nat), C.verdict hb R L = some true := by
  apply R.powers_iff_certificate hb
  rw [hd]
  intro d h
  exact ⟨0,by rw [List.mem_singleton.mp h,Nat.pow_one]⟩

end IMark.Driven.Rules
