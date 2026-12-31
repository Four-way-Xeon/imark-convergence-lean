import IMark.Research.AffineSampleClause

/-!
# Nine progressions for subtractions 1 and 4

The layout is four by four, with the root in row 10, 14 or 15.
Row coefficients at those roots are 180, 360 and 1080 respectively.
For each of the nine indicated residues the scale list gives a
finite neighbourhood in which the certificate looks for a win.
-/

namespace IMark.Long.Column14

open AffineSample

def columns : List Nat := [1,4,6,11,16,19,21,24,29]

def group (h : Nat) : Nat := if h = 1 then 72 else if h = 19 then 216 else 36

def scales (h : Nat) : List Nat :=
  if h = 1 then [4,6,12,18,36]
  else if h = 19 then [1,4,6,9,12,18,36]
  else if h = 16 then [2,6,12]
  else if h = 24 ∨ h = 29 then [1,2,3,6]
  else [6,12]

def scheme (h : Nat) : Scheme :=
  ⟨1,h,4,16,group h,if h = 1 then 14 else if h = 19 then 15 else 10,scales h⟩

def inputs (h : Nat) := (scheme h).inputs

end IMark.Long.Column14
