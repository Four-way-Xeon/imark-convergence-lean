import IMark.Research.GrowthBox
import IMark.Research.PhaseDensity

/-!
# Transporting a change of phase through a full square of scales

A twelve-window test gives a well-defined phase modulo five. Where
both tests succeed, taking an exact double or triple multiplies the
phase by the same number. Adjacent successful tests have equal phases.
-/

namespace IMark.Long.Cascade.Change

open Rank Density PhaseDensity Tracks SlidingGrid
open scoped Classical

variable {u v n m k i j d t : Nat}

noncomputable def colour (u v n : Nat) : Nat :=
  if h : ∃ r, Pure u v n 15 r then Classical.choose h else 0

private theorem pattern (g : Star u v) (h : Full u v n) :
    Pure u v n 15 (colour u v n) := by
  have e := seed g h
  rw [colour,dite_eq_left e]
  exact Classical.choose_spec e

theorem exceptional (g : Star u v) (h : Full u v n)
    (bad : ¬ Matching.Ideal u v n) (z : value u v n = 0) :
    colour u v n % 5 ≠ 0 := by
  intro e
  have f := (pattern g h n (Nat.le_refl _) (by omega)).mp z
  unfold Matching.Ideal at bad
  unfold flank at f
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem phase_unique (g : Star u v) {r s : Nat}
    (pairs : ∀ i, i < 5 → (flank u i r ↔ flank u i s)) : r%5 = s%5 := by
  have table : ∀ x y : Fin 5, (∀ i : Fin 5,
      flank u i.val x.val ↔ flank u i.val y.val) → x.val = y.val := by
    unfold flank
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  apply table ⟨r%5,by omega⟩ ⟨s%5,by omega⟩
  intro i
  have e := pairs i.val i.isLt
  change flank u i.val (r%5) ↔ flank u i.val (s%5)
  unfold flank at e ⊢
  simp only [Nat.mod_mod,Nat.mod_add_mod]
  exact e

theorem adjacent (g : Star u v) (a : Full u v n) (b : Full u v (n+1)) :
    colour u v n % 5 = colour u v (n+1) % 5 := by
  apply phase_unique g
  intro i hi
  let y := n+1+(i+5-(n+1)%5)%5
  have e : y%5 = i := by unfold y; omega
  have p := pattern g a y (by unfold y; omega) (by unfold y; omega)
  have q := pattern g b y (by unfold y; omega) (by unfold y; omega)
  have h := p.symm.trans q
  unfold flank at h ⊢
  have he : (y+u)%5 = (i+u)%5 := by rw [Nat.add_mod y u,e,Nat.add_mod i u,Nat.mod_eq_of_lt hi]
  rw [Nat.mod_eq_of_lt hi]
  rwa [he,e] at h

theorem constant (g : Star u v) (le : n ≤ m)
    (h : ∀ y, n ≤ y → y ≤ m → Full u v y) :
    colour u v n % 5 = colour u v m % 5 := by
  induction m with
  | zero => rw [show n = 0 by omega]
  | succ m ih =>
    by_cases e : n = m+1
    · rw [e]
    exact (ih (by omega) (fun y a b => h _ a (by omega))).trans
      (adjacent g (h m (by omega) (by omega)) (h _ le (by omega)))

theorem project (g : Star u v) (hd : d = 2 ∨ d = 3) (h : Full u v n)
    (q : Full u v (n/d)) :
    colour u v n % 5 = (d*colour u v (n/d))%5 :=
  (GrowthBox.phase g hd (pattern g h) (pattern g q) (by decide) (by decide)).symm

private theorem scale (g : Star u v) (hd : d = 2 ∨ d = 3)
    (h : Full u v n) (q : Full u v (d*n)) :
    colour u v (d*n) % 5 = (d*colour u v n)%5 := by
  have p : d*n/d = n := Nat.mul_div_cancel_left _ (by omega)
  have e := project g hd q (by rwa [p])
  rwa [p] at e

def Square (u v n k : Nat) := ∀ i j, i < k → j < k → Full u v (2^i*3^j*n)

theorem Square.formula (sq : Square u v n k) (g : Star u v) (hi : i < k) (hj : j < k) :
    colour u v (2^i*3^j*n) % 5 = (2^i*3^j*colour u v n)%5 := by
  induction i with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      have left := sq 0 j hi (by omega)
      have right := sq 0 (j+1) hi hj
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at right
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
      have smaller := ih (by omega)
      simp only [Nat.pow_zero,Nat.one_mul] at smaller left
      rw [scale g (.inr rfl) left right,Nat.mul_mod,smaller,← Nat.mul_mod]
  | succ i ih =>
    have left := sq i j (by omega) hj
    have right := sq (i+1) j hi hj
    have eq (x : Nat) : 2^(i+1)*3^j*x = 2*(2^i*3^j*x) := by rw [Nat.pow_succ']; ac_rfl
    rw [eq] at right
    rw [eq,eq]
    rw [scale g (.inl rfl) left right,Nat.mul_mod,ih (by omega),← Nat.mul_mod]

private theorem cancel {x y : Nat} (d : Nat) (hd : d = 2 ∨ d = 3)
    (eq : (d*x)%5 = (d*y)%5) : x%5 = y%5 := by
  rw [Nat.mul_mod d x,Nat.mul_mod d y] at eq
  have tab : ∀ a b : Fin 5, (d%5*a.val)%5 = (d%5*b.val)%5 → a.val=b.val := by
    rcases hd with rfl|rfl <;> decide +kernel
  exact tab ⟨x%5,by omega⟩ ⟨y%5,by omega⟩ eq

private theorem injective {x y : Nat} (i j : Nat)
    (eq : (2^i*3^j*x)%5 = (2^i*3^j*y)%5) : x%5 = y%5 := by
  induction i with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    induction j with
    | zero => simpa using eq
    | succ j ih =>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at eq
      exact ih (cancel 3 (.inr rfl) eq)
  | succ i ih =>
    have e (a : Nat) : 2^(i+1)*3^j*a = 2*(2^i*3^j*a) := by rw [Nat.pow_succ']; ac_rfl
    rw [e,e] at eq
    exact ih (cancel 2 (.inl rfl) eq)

theorem distinct (g : Star u v) (hi : i < k) (hj : j < k)
    (a : Square u v n k) (b : Square u v m k)
    (diff : colour u v n%5 ≠ colour u v m%5) :
    colour u v (2^i*3^j*n)%5 ≠ colour u v (2^i*3^j*m)%5 := by
  rw [a.formula g hi hj,b.formula g hi hj]
  exact fun e => diff (injective i j e)

end IMark.Long.Cascade.Change
