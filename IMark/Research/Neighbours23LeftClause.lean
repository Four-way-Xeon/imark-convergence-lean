import IMark.Research.Neighbours23LLRClause

/-!
# Left neighbours at the smooth multiples of x

The rectangle has eight columns and seven rows. At each point the
left neighbour is a zero and both subtraction options are nonzero.
A further clause assumes that 6x−5 is a zero. Play is checked only on
the interior rows, for negative offsets of at most 1450. Near the
bottom of the rectangle substantially shorter rows suffice.
-/

namespace IMark.Long.Neighbours23.LeftTest

open Rank.Transfer.Check

/-- Packed row boundaries. Row r uses distances t from zero through
offset (r+1) − offset r − 1. -/
def offset (r : Nat) : Nat :=
  (0x272f21811f361e2d1d901d171caa1c41190417ab16f3167116011597152f135d127d11ed1178110c10a3103b0f1e0e7a0dfe0d900d260cbe0c560b940b0e0a9c0a3109c8096008f8086307ec077f071606ae064605de056004f10487041f03b7034f02e70274020901a0013800d000680000
    >>> (16*r)) % 65536

def p (r t : Nat) := 1+offset r+t

def row (r t q : Nat) : Clause :=
  if 56 ≤ r then top
  else if t = 1 ∧ q = 5 then pos (p r 1)
  else if t = 1 ∧ q = 6 then neg (p r 2)
  else if t = 1 ∧ q = 7 then neg (p r 3)
  else if r = 8 ∧ t = 5 ∧ q = 5 then pos (p r 5)
  else if 7 ≤ r ∧ 0 < r%7 ∧ 1 ≤ t ∧ t ≤ 1450 ∧
      offset r+(t+3) < offset (r+1) ∧
      offset (r-7)+t/2 < offset (r-7+1) ∧
      offset (r-1)+t/3 < offset (r-1+1) then
    LLR.play (p r t) (p r (t+2)) (p r (t+3)) (p (r-7) (t/2)) (p (r-1) (t/3)) t q
  else top

def input (u : Nat) : Clause := row ((u-1)/16384) ((u-1)/8%2048) ((u-1)%8)

end IMark.Long.Neighbours23.LeftTest
