import IMark.Research.RayFifthLevel

/-!
# Block semantics for the synchronized tables

The input can be any entering memory, including one outside the
representatives. After the first complete block the output is a
representative, so the exact equality survives all concatenations.
-/

namespace IMark.Driven.Fifth

variable {t : Kind} {k i n : Nat}

def stream (t : Kind) (k : Nat) : Nat → Endo (count t) := (game t k).update
def width (t : Kind) (k i : Nat) := d t k^(i+1)

theorem size (t : Kind) (k i : Nat) : 6 ≤ width t k i :=
  Nat.le_trans (large t k) (by
    unfold width
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := large t k;omega)))

theorem wider (t : Kind) (k i : Nat) : width t k (i+1)=width t k i*d t k :=
  Nat.pow_succ _ _

theorem first_step (t : Kind) (k : Nat) (hn : 0 < n) :
    stream t k (d t k*n)=gate t (out t (letter t k n)) := by
  unfold stream Rules.update
  rw [first_update t k hn]
  rfl

theorem free_step (n : Nat) (hi : 0 < i) (lt : i < d t k) :
    stream t k (d t k*n+i)=plain t := by
  unfold stream Rules.update
  rw [no_input n hi lt]
  rfl

theorem initial (hn : 0 < n) (x : Raw t) (h : i < d t k) :
    steps (stream t k) (d t k*n) (i+1) x =
      Nat.repeat (plain t) i (gate t (out t (letter t k n)) x) := by
  induction i with
  | zero => simp [steps,first_step t k hn];rfl
  | succ i ih =>
    rw [steps,Function.comp_apply,ih (by omega),free_step n (by omega) h]
    rfl

private theorem segments (hn : 0 < n) (x : Raw t)
    (old : ∀ q, 0 < q → ∀ y : Raw t, steps (stream t k) (width t k i*q) (width t k i) y =
      decode t (effect t (level i) (letter t k q) (encode t y)))
    (j : Nat) (hj : j ≤ d t k) :
    let z := steps (stream t k) (width t k (i+1)*n) (width t k i*j) x
    let q := compose t (level i) (letter t k n) (encode t x) j
    encode t z=q ∧ (0 < j → z=decode t q) := by
  dsimp only
  induction j with
  | zero => rw [Nat.mul_zero];exact ⟨rfl,by omega⟩
  | succ j ih =>
    have hd := large t k
    have pos := Nat.mul_pos (by omega : 0 < d t k) hn
    have e : width t k (i+1)*n+width t k i*j=width t k i*(d t k*n+j) := by
      rw [wider,Nat.mul_assoc,Nat.mul_add]
    rw [Nat.mul_succ,steps_add,e,old _ (by omega),at_digit n (by omega),
      (ih (by omega)).1,inverse,compose]
    exact ⟨rfl,fun _ => rfl⟩

theorem aligned_effect (t : Kind) (k i n : Nat) (hn : 0 < n) (x : Raw t) :
    steps (stream t k) (width t k i*n) (width t k i) x =
      decode t (effect t (level i) (letter t k n) (encode t x)) := by
  induction i generalizing n x with
  | zero =>
    have hd := large t k
    have h := initial (k := k) (i := d t k-1) hn x (by omega)
    rw [Nat.sub_add_cancel (by omega),basic] at h
    rw [show width t k 0=d t k from Nat.pow_one _]
    exact h
  | succ i ih =>
    have hd := large t k
    have h := (segments (k := k) (i := i) hn x ih (d t k) (Nat.le_refl _)).2 (by omega)
    rw [← wider,lift] at h
    exact h

end IMark.Driven.Fifth
