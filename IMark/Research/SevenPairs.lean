import IMark.Research.SevenBands

/-!
# Paired mex certificates for sum seven

A row is a set of possible ordered pairs of values in two legal traces.
At a subtraction predecessor either component can differ. At a division
predecessor the two traces use the very same true value. A diagonal row
therefore certifies agreement even when the common value is unknown.

The tables below are untrusted finite data. The checker verifies the
initial Cartesian square, every combination of predecessor rows and
allowed division lists, and the final window of diagonal rows.
-/
namespace IMark.Long.Seven.Pairs

private abbrev Pair := Nat × Nat

private def library : Array (List Pair) :=
  #[
    [(0,0),(1,0),(2,0),(3,0),(4,0),(0,1),(1,1),(2,1),(3,1),(4,1),(0,2),(1,2),(2,2),(3,2),(4,2),(0,3),(1,3),(2,3),(3,3),(4,3),(0,4),(1,4),(2,4),(3,4),(4,4)],
    [(1,1),(2,1),(3,1),(1,2),(2,2),(3,2),(1,3),(2,3),(3,3)],
    [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2),(2,2)],
    [(0,0),(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(3,2),(0,3),(1,3),(2,3),(3,3)],
    [(0,0)],
    [(1,1),(2,1),(1,2),(2,2)],
    [(1,1),(2,1),(3,1),(4,1),(1,2),(2,2),(3,2),(4,2),(1,3),(2,3),(3,3),(4,3),(1,4),(2,4),(3,4),(4,4)],
    [(0,0),(1,0),(2,0),(3,0),(0,1),(1,1),(3,1),(0,2),(2,2),(3,2),(0,3),(1,3),(2,3),(3,3)],
    [(1,1),(3,1),(2,2),(3,2),(1,3),(2,3),(3,3)],
    [(0,0),(1,1),(2,1),(3,1),(1,2),(2,2),(3,2),(1,3),(2,3),(3,3)],
    [(1,1),(2,2)],
    [(2,2),(3,2),(2,3),(3,3)],
    [(1,1)],
    [(0,0),(2,2),(3,3),(4,4)],
    [(1,1),(2,2),(3,3)],
    [(0,0),(1,0),(2,0),(3,0),(4,0),(0,1),(1,1),(3,1),(4,1),(0,2),(2,2),(3,2),(4,2),(0,3),(1,3),(2,3),(3,3),(4,3),(0,4),(1,4),(2,4),(3,4),(4,4)],
    [(0,0),(1,1),(2,1),(3,1),(4,1),(1,2),(2,2),(3,2),(4,2),(1,3),(2,3),(3,3),(4,3),(1,4),(2,4),(3,4),(4,4)],
    [(0,0),(2,0),(3,0),(0,2),(2,2),(3,2),(0,3),(2,3),(3,3)],
    [(2,2)],
    [(1,1),(3,3)],
    [(2,2),(3,3)],
    [(2,2),(3,2),(4,2),(2,3),(3,3),(4,3),(2,4),(3,4),(4,4)],
    [(0,0),(1,1),(3,1),(4,1),(2,2),(3,2),(4,2),(1,3),(2,3),(3,3),(1,4),(2,4),(4,4)],
    [(3,3)],
    [(1,1),(2,2),(3,2),(2,3),(3,3)],
    [(0,0),(2,2),(3,3)]
  ]

def row (data : Array Nat) (t : Nat) : List (Nat × Nat) :=
  library[data[t]?.getD 0]?.getD []

private def combine (x y : Pair) (ds : List Nat) : Pair :=
  (mex (x.1 :: y.1 :: ds), mex (x.2 :: y.2 :: ds))

/-- `special` is zero if unrestricted. Otherwise the division list at
that relative offset is known to contain one. The first update is
always at positive offset. -/
def valid (u r d special : Nat) (data : Array Nat) : Bool :=
  let v := 7-u
  (List.range (d+v)).all fun i =>
    let here := row data i
    (if i < v then (List.range 5).all fun x =>
        (List.range 5).all fun y => here.contains (x,y)
     else (options u ((r+i)%42)).all fun ds =>
       (i == special && !(ds.contains 1)) ||
       (row data (i-v)).all fun x =>
         (row data (i-u)).all fun y => here.contains (combine x y ds)) &&
    (decide (i < d) || here.all fun z => z.1 == z.2)

def data0 : Array Nat :=
  #[0,0,0,0,0,0,1,2,0,2,3,1,4,5,6,2,7,3,8,4,1,2,3,1,9,5,4,5,1,4,8,4,10,4,5,11,4,12,13,12,4,11,12,4,14,4,10,4]

theorem check0 : valid 1 4 42 0 data0 = true := by
  decide +kernel

def data1 : Array Nat :=
  #[0,0,0,0,0,0,1,3,2,15,2,1,4,8,2,6,2,1,11,4,5,16,2,3,17,12,4,1,2,7,3,11,12,4,5,3,1,4,18,19,4,8,9,8,4,14,10,4,5,9,5,4,10,10,4,8,4,10,4,10,20,4]

theorem check1 : valid 1 21 56 0 data1 = true := by
  decide +kernel

def data2 : Array Nat :=
  #[0,0,0,0,0,6,2,3,1,1,4,21,5,4,4,10,12,22,18,8,4,4,5,19,4,10,12,4,4]

theorem check2 : valid 2 25 24 11 data2 = true := by
  decide +kernel

def data3 : Array Nat :=
  #[0,0,0,0,0,6,2,3,1,1,4,6,5,4,4,10,5,22,5,8,4,4,5,11,4,12,12,4,4]

theorem check3 : valid 2 25 24 23 data3 = true := by
  decide +kernel

def data4 : Array Nat :=
  #[0,0,0,0,0,1,1,2,6,2,4,3,8,2,0,5,7,4,3,5,6,2,5,1,4,4,1,5,9,11,8,4,4,5,12,9,18,5,4,4,8,23,9,12,1,4,4,5,18,4,19,12,4]

theorem check4 : valid 2 28 48 0 data4 = true := by
  decide +kernel

def data5 : Array Nat :=
  #[0,0,0,0,1,1,2,0,4,1,1,8,5,4,4,4,11,10,12,24,4,25,4,10]

theorem check5 : valid 3 35 20 0 data5 = true := by
  decide +kernel

def data6 : Array Nat :=
  #[0,0,0,0,1,1,7,2,4,2,3,11,8,2,6,4,3,3,5,5,6,2,4,9,3,5,1,2,1,4,3,2,1,5,7,17,4,2,15,12,8,1,11,4,16,4,12,5,8,18,4,4,4]

theorem check6 : valid 3 40 49 0 data6 = true := by
  decide +kernel

end IMark.Long.Seven.Pairs
