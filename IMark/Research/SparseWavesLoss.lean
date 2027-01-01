import IMark.Research.SparseWavesCount
import IMark.Research.SparseWaves14
import IMark.Research.SparseWaves23

/-!
# Exact interval losses for the two wave constructions

At a centre carrying both an event and the loss projected from a
quarter, the two descriptions refer to the same missing zero. Charge
the projection only if the centre does not itself carry an event.
-/

namespace IMark.Long.SparseWaves

open Density

variable {E : Nat → Prop} {x r k : Nat}

/-- The number of zeros in [30m−6,90m−6) is eventually 24m−r. -/
def Loss (P : Nat → Prop) (r : Nat) :=
  ∃ N, ∀ m, N ≤ m → tally P (30*m-6) (60*m) + r = 24*m

namespace Four

theorem Family.account (h : Family E) (x : Nat) :
    bit (hit E x) + part E 4 x + part E 9 x + part (Twice E) 7 x =
      bit (ordinary 1 x) + part E 5 x := by
  have a : E (x+1) → x%5 = 4 := fun p => by have := h.support p; omega
  have b : E (x+6) → x%5 = 4 := fun p => by have := h.support p; omega
  have c : E (x+2) → x%5 = 3 := fun p => by have := h.support p; omega
  have d : Twice E (x+4) → x%5 = 1 := by
    rintro ⟨_,p⟩
    have := h.support p
    omega
  have off : E (x+1) → E (x+6) → False := by
    intro p q
    have := h.support p
    have := h.support q
    omega
  simp only [part,show x+4-3=x+1 by omega,show x+9-3=x+6 by omega,
    show x+7-3=x+4 by omega,show x+5-3=x+2 by omega]
  unfold bit ordinary hit
  grind (branches := 60)

theorem Family.loss (h : Family E) (a : Rate E r) (b : Rate (Twice E) r) :
    Loss (hit E) (2*r) := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  refine ⟨A+B,?_⟩
  intro m hm
  have eq := total_same (a := 30*m-6) (n := 60*m)
    (f := fun x => bit (hit E x) + part E 4 x + part E 9 x + part (Twice E) 7 x)
    (g := fun x => bit (ordinary 1 x) + part E 5 x) (fun x _ _ => h.account x)
  have bg := ordinary_count (s := 1) (.inl rfl) (30*m-6) m
  unfold tally at bg ⊢
  simp only [total_sum,ha m (by omega) 4 (by decide),ha m (by omega) 9 (by decide),
    ha m (by omega) 5 (by decide),hb m (by omega) 7 (by decide),bg] at eq
  omega

end Four

namespace Triple

def Terminal (E : Nat → Prop) (x : Nat) := Quad E x ∧ ¬ E x

theorem Family.account (h : Family E) (x : Nat) (hx : 3 ≤ x) :
    bit (hit E x) + part E 6 x + part E 1 x + part (Twice E) 5 x +
      part (Twice E) 0 x + part (Terminal E) 1 x =
      bit (ordinary 2 x) + part E 4 x + part (Twice E) 2 x := by
  have a : E (x+3) → x%5 = 2 := fun p => by have := h.shape _ p; omega
  have b : E (x-2) → x%5 = 2 := fun p => by have := h.shape _ p; omega
  have c : E (x+1) → x%5 = 4 := fun p => by have := h.shape _ p; omega
  have d : Twice E (x+2) → x%5 = 3 := fun p => by have := h.bshape p; omega
  have e : Twice E (x-3) → x%5 = 3 := fun p => by have := h.bshape p; omega
  have f : Twice E (x-1) → x%5 = 1 := fun p => by have := h.bshape p; omega
  have g : Quad E (x-2) → x%5 = 2 := fun p => by have := h.cshape p; omega
  have off : E (x+3) → E (x-2) → False := by
    intro p q
    have := h.shape _ p
    have := h.shape _ q
    omega
  have off' : E (x+3) → Quad E (x-2) → False := by
    intro p q
    have := h.shape _ p
    have := h.cshape q
    omega
  have off'' : Twice E (x+2) → Twice E (x-3) → False := by
    intro p q
    have := h.bshape p
    have := h.bshape q
    omega
  simp only [part,show x+6-3=x+3 by omega,show x+1-3=x-2 by omega,
    show x+5-3=x+2 by omega,show x+4-3=x+1 by omega,show x+2-3=x-1 by omega,
    Nat.add_zero]
  unfold bit ordinary hit Terminal
  grind (branches := 60)

theorem Family.loss (h : Family E) (a : Rate E r) (b : Rate (Twice E) r)
    (c : Rate (Terminal E) k) : Loss (hit E) (2*r+k) := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  obtain ⟨C,hc⟩ := c
  refine ⟨A+B+C+1,?_⟩
  intro m hm
  have eq := total_same (a := 30*m-6) (n := 60*m)
    (f := fun x => bit (hit E x) + part E 6 x + part E 1 x + part (Twice E) 5 x +
      part (Twice E) 0 x + part (Terminal E) 1 x)
    (g := fun x => bit (ordinary 2 x) + part E 4 x + part (Twice E) 2 x)
    (fun x l _ => h.account x (by omega))
  have bg := ordinary_count (s := 2) (.inr rfl) (30*m-6) m
  unfold tally at bg ⊢
  simp only [total_sum,ha m (by omega) 6 (by decide),ha m (by omega) 1 (by decide),
    ha m (by omega) 4 (by decide),hb m (by omega) 5 (by decide),hb m (by omega) 0 (by decide),
    hb m (by omega) 2 (by decide),hc m (by omega) 1 (by decide),bg] at eq
  omega

end Triple

end IMark.Long.SparseWaves
