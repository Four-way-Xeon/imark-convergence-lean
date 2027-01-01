import IMark.Research.RayOneFrames

/-!
# Exact effects on aligned blocks of arbitrary height

The update stream for {1,2} with divisor d reads every d-th site of
the true word, with empty division inputs in between. A block of
width d^(i+1) therefore uses the level-i table of its prefix letter.
-/

namespace IMark.Driven.OneModThree

variable {k i n : Nat}

def stream (k : Nat) : Nat → Endo 16 := (game k).update

def width (k i : Nat) := d k^(i+1)

theorem width_pos (k i : Nat) : 0 < width k i := Nat.pow_pos (by have := large k;omega)

theorem width_large (k i : Nat) : 4 ≤ width k i :=
  Nat.le_trans (large k) (by
    unfold width
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := large k;omega)))

theorem wider (k i : Nat) : width k (i+1)=width k i*d k := Nat.pow_succ _ _

theorem first_update (k : Nat) (hn : 0 < n) :
    stream k (d k*n) = first (letter k n) := by
  have hd := large k
  have h := inputs (k := k) (n := n) (i := 0) (by omega)
    (Nat.mul_pos (by omega) hn)
  rw [ite_eq_left rfl,correct] at h
  unfold stream Rules.update
  rw [show (game k).inputs (d k*n)=[score k n] from h]
  rfl

theorem free_update (k n : Nat) (hi : 0 < i) (small : i < d k) :
    stream k (d k*n+i) = plain := by
  unfold stream Rules.update
  rw [inputs small (by omega),ite_eq_right (by omega)]
  rfl

private theorem initial (k : Nat) (hn : 0 < n) (x : Memory) (h : i < d k) :
    steps (stream k) (d k*n) (i+1) x =
      Nat.repeat plain i (first (letter k n) x) := by
  induction i with
  | zero => simp [steps,first_update k hn];rfl
  | succ i ih =>
    rw [steps,Function.comp_apply,ih (by omega),free_update k n (by omega) h]
    rfl

private theorem segments (hn : 0 < n) (x : Memory)
    (old : ∀ q, 0 < q → ∀ y : Memory, steps (stream k) (width k i*q) (width k i) y =
      effect (level k i) (letter k q) y)
    (j : Nat) (hj : j ≤ d k) :
    steps (stream k) (width k (i+1)*n) (width k i*j) x =
      compose (level k i) (letter k n) x j := by
  induction j with
  | zero => rw [Nat.mul_zero];rfl
  | succ j ih =>
    have hd := large k
    have pos := Nat.mul_pos (by omega : 0 < d k) hn
    have e : width k (i+1)*n+width k i*j=width k i*(d k*n+j) := by
      rw [wider,Nat.mul_assoc,Nat.mul_add]
    rw [Nat.mul_succ,steps_add,ih (by omega),e,old _ (by omega),at_digit n (by omega)]
    rfl

theorem aligned_effect (k i n : Nat) (hn : 0 < n) (x : Memory) :
    steps (stream k) (width k i*n) (width k i) x =
      effect (level k i) (letter k n) x := by
  induction i generalizing n x with
  | zero =>
    have hd := large k
    have h := initial (i := d k-1) k hn x (by omega)
    rw [Nat.sub_add_cancel (by omega),basic] at h
    rw [show width k 0=d k from Nat.pow_one _]
    exact h
  | succ i ih =>
    have h := segments (k := k) (i := i) hn x ih (d k) (Nat.le_refl _)
    rw [← wider,lift] at h
    exact h

end IMark.Driven.OneModThree
