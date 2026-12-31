import Std

/-!
# Ternary scales for an arbitrary predicate on the natural numbers

All intervals use integer endpoints after scaling by a power of three.
The gaps exclude points at *all* sufficiently large scales. An interval
with no smaller gap therefore meets the predicate at arbitrarily large
scales in every open subinterval.
-/

namespace IMark.Ternary

/-- Eventual emptiness of [a,b] on the ternary scales of d times P. -/
def Gap (P : Nat → Prop) (d a b : Nat) : Prop :=
  ∃ N, ∀ k, N ≤ k → ∀ m, a*3^k ≤ d*m → d*m ≤ b*3^k → ¬ P m

/-- Every open interval contains a smaller interval with a gap. -/
def ND (P : Nat → Prop) : Prop :=
  ∀ a b : Nat, 0 < a → a < b → ∃ r l h : Nat,
    a*3^r < l ∧ l < h ∧ h < b*3^r ∧ Gap P 1 l h

/-- Transfer of gaps from dyadic divisors to any interior subinterval. -/
def Transfer (P : Nat → Prop) (K : Nat) : Prop :=
  ∀ a b : Nat, 0 < a → a < b →
    (∀ i : Nat, 1 ≤ i → i ≤ K → Gap P (2^i) a b) →
    ∀ l h : Nat, a < l → l < h → h < b → Gap P 1 l h

/-- Every smaller ternary interval inside some positive open interval
meets P at arbitrarily large scales. -/
def Interior (P : Nat → Prop) : Prop :=
  ∃ a b : Nat, 0 < a ∧ a < b ∧ ∀ r l h : Nat,
    a*3^r < l → l < h → h < b*3^r →
      ∀ N, ∃ k, N ≤ k ∧ ∃ m, l*3^k ≤ m ∧ m ≤ h*3^k ∧ P m

theorem interior_iff {P : Nat → Prop} : Interior P ↔ ¬ ND P := by
  unfold Interior ND Gap
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨a,b,ha,hab,hit⟩ nd
    obtain ⟨r,l,h,hl,lh,hr,N,miss⟩ := nd a b ha hab
    obtain ⟨k,hk,m,hm,hm',p⟩ := hit r l h hl lh hr N
    exact miss k hk m hm hm' p
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a b ha hab
    apply Classical.byContradiction
    intro full
    apply no
    refine ⟨a,b,ha,hab,?_⟩
    intro r l t hl lt ht N
    apply Classical.byContradiction
    intro miss
    apply full
    refine ⟨r,l,t,hl,lt,ht,N,?_⟩
    exact fun k hk m lo hi p => miss ⟨k,hk,m,lo,hi,p⟩

end IMark.Ternary
