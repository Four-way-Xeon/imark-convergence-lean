import IMark.Research.WaitProductFinite

/-!
# Four interval products per source state

A row describes one block of length P. Its entries are the effects of
the entire block, the prefix ending at h, the suffix starting at l,
and the interval [l,h). Natural subtraction makes the last entry the
identity if l > h. A new high digit can reverse the order of the
endpoints, so even in that case the two boundary effects are retained.
-/

namespace IMark.Driven.Joint.Blocks

variable {M : Nat}

abbrev Row (M : Nat) := Endo M × Endo M × Endo M × Endo M

def Row.whole (r : Row M) := r.1
def Row.head (r : Row M) := r.2.1
def Row.tail (r : Row M) := r.2.2.1
def Row.middle (r : Row M) := r.2.2.2

def rowCatalogue (M : Nat) : Catalogue (Row M) :=
  let E := (Catalogue.fin M).arrow (Catalogue.fin M) id
  E.prod (E.prod (E.prod E))

structure Fits (F : Nat → Endo M) (P l h start : Nat) (r : Row M) : Prop where
  whole : r.whole = steps F start P
  head : r.head = steps F start h
  tail : r.tail = steps F (start+l) (P-l)
  middle : r.middle = steps F (start+l) (h-l)

def unitRow (u : Endo M) : Row M := (u,id,u,id)

theorem unitRow_fits (F : Nat → Endo M) (start : Nat) :
    Fits F 1 0 0 start (unitRow (F start)) := by
  constructor <;> rfl

/-- Combine n whole rows in increasing order, beginning at index i. -/
def span (rows : Nat → Row M) (i n : Nat) : Endo M :=
  steps (fun j => (rows j).whole) i n

/-- Combine two boundary pieces with any intervening whole rows. -/
def between (rows : Nat → Row M) (x y : Nat) : Endo M :=
  if x < y then
    (rows y).head ∘ (span rows (x+1) (y-(x+1)) ∘ (rows x).tail)
  else if x = y then (rows x).middle else id

def expand (rows : Nat → Row M) (b x y : Nat) : Row M :=
  (span rows 0 b,
   (rows y).head ∘ span rows 0 y,
   span rows (x+1) (b-(x+1)) ∘ (rows x).tail,
   between rows x y)

variable {F : Nat → Endo M} {P l h start B : Nat} {rows : Nat → Row M}

private theorem join {s t m n : Nat} (e : s + m = t) :
    steps F t n ∘ steps F s m = steps F s (m+n) := by
  subst t
  funext u
  exact (steps_add F s m n u).symm

theorem span_fits (ok : ∀ i, i < B → Fits F P l h (start+P*i) (rows i))
    (i n : Nat) (size : i+n ≤ B) :
    span rows i n = steps F (start+P*i) (P*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    change (rows (i+n)).whole ∘ span rows i n = _
    rw [(ok _ (by omega)).whole,ih (by omega),Nat.mul_succ]
    exact join (by rw [Nat.mul_add,Nat.add_assoc])

theorem between_fits (ok : ∀ i, i < B → Fits F P l h (start+P*i) (rows i))
    (ll : l < P) (hh : h < P) {x y : Nat} (hx : x < B) (hy : y < B) :
    between rows x y = steps F (start+(P*x+l)) (P*y+h-(P*x+l)) := by
  unfold between
  split
  · next lt =>
      have le := Nat.mul_le_mul_left P (show x+1 ≤ y by omega)
      rw [Nat.mul_succ] at le
      rw [(ok y hy).head,(ok x hx).tail, span_fits ok _ _ (by omega)]
      rw [join (by rw [Nat.mul_succ]; omega),
          join (by rw [Nat.mul_sub,Nat.mul_succ]; omega), Nat.add_assoc start (P*x) l]
      congr 1
      rw [Nat.mul_sub,Nat.mul_succ]
      omega
  split
  · next eq =>
      subst y
      rw [(ok x hx).middle,Nat.add_assoc start (P*x) l,Nat.add_sub_add_left]
  next ne =>
    have le := Nat.mul_le_mul_left P (show y+1 ≤ x by omega)
    rw [Nat.mul_succ] at le
    rw [Nat.sub_eq_zero_of_le (show P*y+h ≤ P*x+l by omega)]
    rfl

theorem expand_fits (ok : ∀ i, i < B → Fits F P l h (start+P*i) (rows i))
    (ll : l < P) (hh : h < P) {x y : Nat} (hx : x < B) (hy : y < B) :
    Fits F (P*B) (P*x+l) (P*y+h) start (expand rows B x y) := by
  constructor
  · change span rows 0 B = _
    rw [span_fits ok _ _ (by omega),Nat.mul_zero,Nat.add_zero]
  · change (rows y).head ∘ span rows 0 y = _
    rw [(ok y hy).head,span_fits ok _ _ (by omega),Nat.mul_zero,Nat.add_zero]
    exact join rfl
  · change span rows (x+1) (B-(x+1)) ∘ (rows x).tail = _
    have le := Nat.mul_le_mul_left P (show x+1 ≤ B by omega)
    rw [Nat.mul_succ] at le
    rw [(ok x hx).tail,span_fits ok _ _ (by omega),join (by rw [Nat.mul_succ];omega),
       Nat.add_assoc start (P*x) l]
    congr 1
    rw [Nat.mul_sub,Nat.mul_succ]
    omega
  · exact between_fits ok ll hh hx hy

end IMark.Driven.Joint.Blocks
