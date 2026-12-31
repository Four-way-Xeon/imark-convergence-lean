import IMark.Research.Transfer14FrontCommon

/-!
# The extra transition on a prescribed residue class

The modulus is imposed on the nearest block index. Both neighbouring
heaps at distance thirty are assumed to be extra zeros.
-/

namespace IMark.Long.Front.Config

def Fixed (g : Config) : Prop :=
  ∀ x i, 54000 ≤ x → g.Valid x i → g.Extra (x-30) → g.Extra (x+30) →
    ((x+2)/5)%108 = (((x%30+2)/5+5)%6+1) → g.Next x i 2000000

end IMark.Long.Front.Config
