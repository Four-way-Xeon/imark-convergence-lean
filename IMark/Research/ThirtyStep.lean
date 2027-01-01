import IMark.Research.ThirtyMass

/-!
# Coupling period-thirty words across exact divisions

A long thirty-periodic interval has one of ten templates. Compare
two such intervals by the actual division move at d·x, d = 2 or 3.
When the other division is unavailable, failure of both subtraction
moves to reach a zero forces the value at x if d·x is nonzero.

For d = 2 this fixes the lower template. It is always ordinary,
including when the upper template is sparse. For d = 3 the
remaining ambiguity disappears on the four centres x, 2x, 3x, 6x.
-/

namespace IMark.Long.ThirtyStep

open ThirtyPattern Matching Density Tracks

variable {u v d a b x p q r s : Nat}

/-- The centre residue of either an ordinary or a sparse template. -/
def centre (q : Nat) := if q < 5 then (5-q)%5 else q%5

private abbrev test (u v d p q t : Nat) :=
  (pattern u v q (d*t) = true → pattern u v p t ≠ true) ∧
  (¬(5-d) ∣ d*t → pattern u v q (d*t) = true ∨
    pattern u v q (d*t-v) = true ∨ pattern u v q (d*t-u) = true ∨ pattern u v p t = true)

private abbrev passes (u v d p q : Nat) :=
  ∀ t : Fin 30, test u v d p q (t.val+30)

set_option maxHeartbeats 5000000 in
private theorem two_table (g : Row u v) (p q : Fin 10)
    (edge : passes u v 2 p.val q.val) :
    5 ≤ p.val ∧ centre q.val=(2*centre p.val)%5 := by
  revert edge p q
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

set_option maxHeartbeats 5000000 in
private theorem three_table (g : Row u v) (p q : Fin 10)
    (edge : passes u v 3 p.val q.val) :
    (5 ≤ q.val → 5 ≤ p.val ∧ centre q.val=(3*centre p.val)%5) ∧
    (centre q.val=(3*centre p.val)%5 → 5 ≤ p.val) := by
  revert edge p q
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem check (g : Row u v) (hd : d=2 ∨ d=3) (hp : p < 10) (hq : q < 10)
    (small : Shape u v x (x+2734) p) (big : Shape u v (d*x) (d*x+2734) q) :
    passes u v d p q := by
  intro t
  let m := x+4+(t.val+30-(x+4)%30)%30
  have same : m%30=(t.val+30)%30 := by unfold m;omega
  have lo : x+4 ≤ m := by unfold m;omega
  have up : m≤x+33 := by unfold m;omega
  have gv : 0 < u ∧ u < v ∧ v ≤ 4 := by unfold Row at g;omega
  have gt : v ≤ d*m := by rcases hd with rfl|rfl <;> omega
  have atLow : value u v m=0 ↔ pattern u v p (t.val+30) = true := by
    rw [small m (by omega) (by omega),pattern_congr hp same]
  have atTop (i : Nat) (le : i ≤ 4) :
      value u v (d*m-i)=0 ↔ pattern u v q (d*(t.val+30)-i) = true := by
    rw [big _ (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega)]
    rw [pattern_congr hq (show (d*m-i)%30=(d*(t.val+30)-i)%30 by
      rcases hd with rfl|rfl <;> omega)]
  have top := atTop 0 (by decide)
  simp only [Nat.sub_zero] at top
  constructor
  · intro hit on
    exact quotient_ne hd (by omega) (top.mpr hit) (atLow.mpr on)
  intro off
  rw [← top,← atTop v gv.2.2,← atTop u (by omega),← atLow]
  by_cases z : value u v (d*m)=0
  · exact .inl z
  by_cases left : value u v (d*m-v)=0
  · exact .inr (.inl left)
  by_cases right : value u v (d*m-u)=0
  · exact .inr (.inr (.inl right))
  refine .inr (.inr (.inr ?_))
  have options := gate_cases (gate_of_ne gv.1 gv.2.1 gt z left right)
  rcases hd with rfl|rfl
  · rcases options with ⟨_,hit⟩|⟨_,_⟩
    · simpa using hit
    omega
  rcases options with ⟨_,_⟩|⟨_,hit⟩
  · omega
  simpa using hit

/-- A template at a fixed observation length. -/
structure Word (u v x p : Nat) : Prop where
  label : p < 10
  shape : Shape u v x (x+2734) p

def Period (u v x : Nat) := Segment u v x (x+2734) 30

theorem word (g : Row u v) (h : Period u v x) : ∃ p, Word u v x p := by
  obtain ⟨p,hp,a⟩ := classify g h (by omega)
  exact ⟨p,hp,a⟩

theorem Word.double (low : Word u v x p) (high : Word u v (2*x) q) (g : Row u v) :
    5 ≤ p ∧ centre q=(2*centre p)%5 :=
  two_table g ⟨p,low.label⟩ ⟨q,high.label⟩
    (check g (.inl rfl) low.label high.label low.shape high.shape)

theorem Word.triple (low : Word u v x p) (high : Word u v (3*x) q) (g : Row u v) :
    (5 ≤ q → 5 ≤ p ∧ centre q=(3*centre p)%5) ∧
    (centre q=(3*centre p)%5 → 5 ≤ p) :=
  three_table g ⟨p,low.label⟩ ⟨q,high.label⟩
    (check g (.inr rfl) low.label high.label low.shape high.shape)

/-- The two routes to the top have the same phase. Only the top
can still be sparse, and even there the centre is prescribed. -/
theorem square (g : Row u v) (base : Word u v x p) (two : Word u v (2*x) q)
    (three : Word u v (3*x) r) (six : Word u v (6*x) s) :
    5≤p ∧ 5≤q ∧ 5≤r ∧ centre q=(2*centre p)%5 ∧ centre r=(3*centre p)%5 ∧
      centre s=(6*centre p)%5 := by
  obtain ⟨op,hp⟩ := base.double two g
  obtain ⟨orr,hr⟩ := three.double (by rwa [show 2*(3*x)=6*x by omega] : Word u v (2*(3*x)) s) g
  have phase := ((base.triple three g).1 orr).2
  have top := two.triple (by rwa [show 3*(2*x)=6*x by omega] : Word u v (3*(2*x)) s) g
  exact ⟨op,top.2 (by omega),orr,hp,phase,by omega⟩

/-- A lower period-thirty interval and its doubled counterpart
force period five below, excluding a simultaneous score-one period. -/
theorem doubled (g : Row u v) (low : Period u v x) (high : Period u v (2*x)) :
    Segment u v x (x+2734) 5 ∧ ¬ Level u v x (x+2734) 30 1 := by
  obtain ⟨p,base⟩ := word g low
  obtain ⟨q,top⟩ := word g high
  have ord := (base.double top g).1
  refine ⟨base.shape.five ord base.label,fun one => ?_⟩
  obtain ⟨r,lt,shape⟩ := ThirtyPattern.low g low one (by omega)
  have := base.shape.unique shape g base.label (by omega) (by omega)
  omega

end IMark.Long.ThirtyStep
