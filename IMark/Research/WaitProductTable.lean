import IMark.Research.WaitProductBlocks
import IMark.Research.WaitGraphDigits

/-!
# Reading intervals of an automatic transformation stream

The source machine promises correctness on positive inputs. The extra
state none skips leading zeroes and supplies the independently chosen
update at index zero. The interval table consumes the digits in reverse
order via foldr. Unconsumed high parts can be supplied directly at the
end, which will handle the two final carries of an addition.
-/

namespace IMark.Driven.Joint.Blocks

variable {b N M : Nat} (T : Driver b N M) (hb : 1 < b)

abbrev Table (N M : Nat) := Option (Fin N) → Row M

def tableCatalogue (N M : Nat) : Catalogue (Table N M) :=
  (Catalogue.fin N).option.arrow (rowCatalogue M) (fun _ => unitRow id)

def state (z : Nat) : Option (Fin N) :=
  if z = 0 then none else some (T.A.run hb z)

/-- Out-of-range digits are never used when growing a block. -/
def child (q : Option (Fin N)) (i : Nat) : Option (Fin N) :=
  if hi : i < b then
    match q with
    | none => if i = 0 then none else some (T.A.first ⟨i,hi⟩)
    | some s => some (T.A.step s ⟨i,hi⟩)
  else none

theorem child_state (z i : Nat) (hi : i < b) :
    child T (state T hb z) i = state T hb (b*z+i) := by
  by_cases zero : z = 0
  · subst z
    simp only [state,child,dite_eq_left hi,Nat.mul_zero,Nat.zero_add,ite_true]
    rw [show T.A.run hb i = T.A.first ⟨i,hi⟩ from T.A.initial hb ⟨i,hi⟩]
  have big : 0 < b*z := Nat.mul_pos (by omega) (by omega)
  simp only [state,child,dite_eq_left hi, ite_eq_right zero,
    ite_eq_right (show b*z+i ≠ 0 by omega)]
  exact congrArg some (T.A.advance hb (show 0 < z by omega) ⟨i,hi⟩).symm

def first (zero : Endo M) : Table N M
  | none => unitRow zero
  | some q => unitRow (T.emit q)

def grow (d : Letter b) (rows : Table N M) : Table N M :=
  fun q => expand (fun i => rows (child T q i)) b d.1.val d.2.val

def finish (rows : Table N M) (x y : Nat) : Endo M :=
  between (fun i => rows (state T hb i)) x y

def Accurate (F : Nat → Endo M) (P l h : Nat) (rows : Table N M) : Prop :=
  ∀ z, Fits F P l h (P*z) (rows (state T hb z))

variable {F : Nat → Endo M} {P l h : Nat} {rows : Table N M}

theorem first_accurate (read : T.Reads hb F) :
    Accurate T hb F 1 0 0 (first T (F 0)) := by
  intro z
  rw [Nat.one_mul]
  by_cases e : z = 0
  · subst z
    simpa only [state,ite_true,first] using unitRow_fits F 0
  simp only [state,ite_eq_right e,first,← read z (by omega)]
  exact unitRow_fits F z

theorem grow_accurate (ok : Accurate T hb F P l h rows) (ll : l < P) (hh : h < P)
    (d : Letter b) :
    Accurate T hb F (P*b) (P*d.1.val+l) (P*d.2.val+h) (grow T d rows) := by
  intro z
  unfold grow
  apply expand_fits _ ll hh d.1.isLt d.2.isLt
  intro i hi
  rw [child_state T hb z i hi, Nat.mul_assoc,← Nat.mul_add]
  exact ok _

theorem finish_accurate (ok : Accurate T hb F P l h rows) (ll : l < P) (hh : h < P)
    (x y : Nat) :
    finish T hb rows x y = steps F (P*x+l) (P*y+h-(P*x+l)) := by
  have enough : ∀ i, i < x+y+1 →
      Fits F P l h (0+P*i) ((fun j => rows (state T hb j)) i) :=
    fun i _ => by rw [Nat.zero_add]; exact ok i
  simpa only [finish,Nat.zero_add] using
    between_fits enough ll hh (x := x) (y := y) (by omega) (by omega)

/-- The input word itself is most significant digit first. -/
def readTable (zero : Endo M) (w : List (Letter b)) : Table N M :=
  w.foldr (grow T) (first T zero)

theorem left_cons (d : Letter b) (w : List (Letter b)) :
    fst (d::w) = b^w.length*d.1.val + fst w := by
  rw [show d::w=[d]++w from rfl, fst_append,show fst [d] = d.1.val by simp [fst,number]]

theorem right_cons (d : Letter b) (w : List (Letter b)) :
    snd (d::w) = b^w.length*d.2.val + snd w := by
  rw [show d::w=[d]++w from rfl, snd_append,show snd [d] = d.2.val by simp [snd,number]]

theorem readTable_accurate (read : T.Reads hb F) (w : List (Letter b)) :
    Accurate T hb F (b^w.length) (fst w) (snd w) (readTable T (F 0) w) := by
  induction w with
  | nil => exact first_accurate T hb read
  | cons d w ih =>
    have e := grow_accurate T hb ih (fst_lt (by omega) w) (snd_lt (by omega) w) d
    rw [left_cons,right_cons,List.length_cons,Nat.pow_succ]
    exact e

/-- The product over a half-open interval, with the identity returned
for equal or reversed endpoints. This includes the empty word. -/
theorem interval_product (read : T.Reads hb F) (w : List (Letter b)) :
    (readTable T (F 0) w none).middle = steps F (fst w) (snd w - fst w) := by
  have ok := (readTable_accurate T hb read w 0).middle
  simpa only [state,ite_true,Nat.mul_zero,Nat.zero_add] using ok

end IMark.Driven.Joint.Blocks
