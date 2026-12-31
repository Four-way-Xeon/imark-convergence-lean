import IMark.Research.Transfer14FrontCells

/-!
# Additional premises at a prescribed block index

The transition test changes only the mode-dependent premises. At a
given residue of n modulo 108, each clock for which 216 d divides
108 times the row factor is determined. This gives a smaller proof
than widening every one of the forty-nine rows.
-/

namespace IMark.Long.Front.Local.FixedTest

open Rank.Transfer.Check

def pick (g : Config) (i j : Nat) : Clause :=
  if j < 5 then Local.pick g i j
  else if j = 5 then neg (mode i) ||| pos (p 24 (rootCol (i%30)+30))
  else if j = 6 then neg (mode i) ||| pos (p 24 (rootCol (i%30)-30))
  else
    let r := (j-7)/2
    let d := 2+(j-7)%2
    let k := ((i%30+2)/5+5)%6+1
    if r < 49 ∧ 216*d ∣ 108*factor r then
      neg (mode i) ||| pos (clk r d ((k*factor r/216)%d))
    else top

def part (g : Config) (k i j : Nat) : Clause :=
  if k = 50 then pick g i j else Local.part g k i j

def input (g : Config) (u : Nat) : Clause :=
  part g ((u-1)/32768) (((u-1)/128)%256) ((u-1)%128)

end IMark.Long.Front.Local.FixedTest
