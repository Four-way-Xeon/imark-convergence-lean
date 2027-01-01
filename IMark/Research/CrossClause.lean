import IMark.Research.OneBitClause

/-!
# Two independent comparison panels

Each game has its own base, a multiple of 36. A row indexed by 0 or 1
holds an arbitrary trajectory. Rows indexed by larger denominators
use genuine values in that game. The final clause family forbids
one specified pair of mismatch flags at offsets 34 through 65.
-/

namespace IMark.Long.Cross.Checks

open SplitCount Rank.Transfer.Check
open OneBit (stride)

def plan (u v : Nat) : Spec := ⟨u,v,36,26,6⟩

def differ (flag : Bool) (i : Nat) := if flag then neg i else pos i

def exclude (p q : Bool) (j : Nat) : Clause :=
  if j < 32 then differ p (err (38+j)) ||| differ q (stride+err (38+j))
  else top

def input (p q : Bool) (n : Nat) : Clause :=
  let t := (n-1)%65536
  match (n-1)/65536 with
  | 0 => (plan 1 4).play (t/2048) (t/8%256) (t%8)
  | 1 => (plan 2 3).play (t/2048) (t/8%256) (t%8) <<< (2*stride)
  | 2 => (plan 1 4).compare (t/8%256) (t%8)
  | 3 => (plan 2 3).compare (t/8%256) (t%8) <<< (2*stride)
  | _ => exclude p q t

end IMark.Long.Cross.Checks
