import IMark.Research.OppositePowers

/-!
# Consequences of a persistent set of residues

On a set closed under both translations and doubling, true zeros
at every late heap congruent to six modulo twelve force all late
odd heaps to be nonzero. The even heaps whose triples belong to
the set are nonzero as well. Consequently doubling toggles the
outcome at late multiples of three inside the set.
-/

namespace IMark.Long.Opposite

open Tracks

variable {A x y k h n p : Nat} {P : Nat → Prop}

structure Closed (A x y k : Nat) (P : Nat → Prop) : Prop where
  left : ∀ n, P (n+x) ↔ P n
  right : ∀ n, P (n+y) ↔ P n
  twice : ∀ n, P (2*n) ↔ P n
  hits : ∀ n, cut A x y k ≤ n → n%12=6 → P n → Z A x y n

namespace Closed

private theorem sub (c : Closed A x y k P) (pick : p=x ∨ p=y) (le : p ≤ n)
    (live : P n) : P (n-p) := by
  have e : P (n-p+p) ↔ P (n-p) := by
    rcases pick with rfl|rfl
    · exact c.left _
    exact c.right _
  exact e.mp (by rwa [Nat.sub_add_cancel le])

private theorem sub3 (c : Closed A x y k P) (pick : p=x ∨ p=y) (le : p ≤ n)
    (live : P (3*n)) : P (3*(n-p)) := by
  have a := c.sub pick (by omega : p ≤ 3*n) live
  have b := c.sub pick (by omega : p ≤ 3*n-p) a
  have d := c.sub pick (by omega : p ≤ 3*n-p-p) b
  rwa [show 3*(n-p) = 3*n-p-p-p by omega]

theorem odd (c : Closed A x y k P) (g : Game A x y k h)
    (large : cut A x y k + y ≤ n) (par : ¬2 ∣ n) (live : P n) : ¬Z A x y n := by
  have := g.facts
  by_cases d : 3 ∣ n
  · exact g.avoid (by omega) (.inl rfl)
      (c.hits _ (by omega) (by omega) ((c.twice n).mpr live))
  have loc : (n+x)%12=6 ∨ (n+y)%12=6 ∨ (n-x)%12=6 ∨ (n-y)%12=6 := by
    have unit : n%3 = x%3 ∨ n%3 = y%3 := by omega
    have l : 3 ∣ n-x ∨ 3 ∣ n-y := by omega
    have r : 3 ∣ n+x ∨ 3 ∣ n+y := by
      rcases l with a|a
      · right
        have := Nat.dvd_add a (show 3 ∣ x+y by omega)
        rwa [show n-x+(x+y)=n+y by omega] at this
      left
      have := Nat.dvd_add a (show 3 ∣ x+y by omega)
      rwa [show n-y+(x+y)=n+x by omega] at this
    have factor (m : Nat) (d : 3 ∣ m) (e : m%4 = 2) : m%12 = 6 := by omega
    by_cases e : (n+x)%4 = 2
    · rcases r with r|r
      · exact .inl (factor _ r e)
      exact .inr (.inl (factor _ r (by omega)))
    rcases l with l|l
    · exact .inr (.inr (.inl (factor _ l (by omega))))
    exact .inr (.inr (.inr (factor _ l (by omega))))
  rcases loc with l|l|l|l
  · have z := c.hits _ (by omega) l ((c.left n).mpr live)
    simpa using ((g.zero (by omega)).mp z).1
  · have z := c.hits _ (by omega) l ((c.right n).mpr live)
    simpa using ((g.zero (by omega)).mp z).2.1
  · exact fun z => ((g.zero (by omega)).mp z).1
      (c.hits _ (by omega) l (c.sub (.inl rfl) (by omega) live))
  exact fun z => ((g.zero (by omega)).mp z).2.1
    (c.hits _ (by omega) l (c.sub (.inr rfl) (by omega) live))

private theorem barred (c : Closed A x y k P) (g : Game A x y k h)
    (large : cut A x y k ≤ n) (par : n%4 = 2) (live : P (3*n)) : ¬Z A x y n :=
  g.avoid (by omega) (.inr rfl) (c.hits _ (by omega) (by omega) live)

theorem below (c : Closed A x y k P) (g : Game A x y k h)
    (large : cut A x y k+2*y ≤ n) (par : 2 ∣ n) (live : P (3*n)) : ¬Z A x y n := by
  have := g.facts
  by_cases two : n%4=2
  · exact c.barred g (by omega) two live
  have pick : ∃ p, (p=x ∨ p=y) ∧ ¬3 ∣ n-p := by
    by_cases d : 3 ∣ n-x
    · exact ⟨y,.inr rfl,by omega⟩
    exact ⟨x,.inl rfl,d⟩
  obtain ⟨p,e,unit⟩ := pick
  have w := c.sub3 e (by omega : p ≤ n) live
  intro hit
  rcases g.back (by unfold cut at large; omega) par hit e unit with l|r
  · exact c.barred g (by omega) (by omega) (c.sub3 (.inl rfl) (by omega) w) l
  exact c.barred g (by omega) (by omega) (c.sub3 (.inr rfl) (by omega) w) r

theorem toggle (c : Closed A x y k P) (g : Game A x y k h)
    (large : 3*cut A x y k ≤ n) (three : 3 ∣ n) (live : P n) :
    Z A x y (2*n) ↔ ¬Z A x y n := by
  have := g.facts
  have len : 4*y ≤ cut A x y k := by unfold cut; omega
  have pos := g.size
  have pn : 0 < A*n := Nat.mul_pos pos (by omega)
  have up := (c.twice n).mpr live
  refine ⟨g.avoid (by omega) (.inl rfl),?_⟩
  intro no
  apply (g.zero (by omega)).mpr
  refine ⟨c.odd g (by omega) (by omega) (c.sub (.inl rfl) (by omega) up),
    c.odd g (by omega) (by omega) (c.sub (.inr rfl) (by omega) up),?_⟩
  intro gate
  rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
  · exact no (by unfold Z; rwa [Nat.mul_left_comm A 2,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at z)
  apply c.below g (n := 2*n/3) (by omega) (by omega)
    (by rwa [show 3*(2*n/3)=2*n by omega])
  unfold Z
  rwa [Nat.mul_div_assoc _ (by omega : 3 ∣ 2*n)] at z

theorem even_powers (c : Closed A x y k P) (g : Game A x y k h)
    (large : 3*cut A x y k ≤ n) (row : n%12 = 6) (live : P n) (i : Nat) :
    Z A x y (4^i*n) ∧ P (4^i*n) ∧ 3 ∣ 4^i*n := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact ⟨c.hits n (by omega) row live,live,by omega⟩
  | succ i ih =>
    obtain ⟨hit,on,d⟩ := ih
    have l := Nat.le_mul_of_pos_left n (show 0 < 4^i from Nat.pow_pos (by decide))
    have twice := (c.twice _).mpr on
    have no := g.avoid (show 0 < 4^i*n by omega) (.inl rfl)
    have win : ¬Z A x y (2*(4^i*n)) := fun z => no z hit
    rw [Nat.pow_succ',Nat.mul_assoc,show 4*(4^i*n)=2*(2*(4^i*n)) by omega]
    exact ⟨(c.toggle g (by omega) (by omega) twice).mpr win,(c.twice _).mpr twice,by omega⟩

end Closed
end IMark.Long.Opposite
