import IMark.Research.FlankData

/-!
# A local two-residue test and a three-row obstruction

In the (2,3) game, excluding zeros at offsets ±1 modulo five
precludes zeros both at the centre and at any exact half or third
of the centre, away from the endpoints. Thus a uniform bound forces
frequent visits to every such pair. It also bounds the length of
an interval admitting three arbitrary complete progressions, on
rows 1, 2 and 3.

The (1,4) local implication covers the centre and its exact third.
The corresponding frequency statement includes the exact half as
an alternative witness.
-/

namespace IMark.Long.FlankGap

open Tracks

variable {u v d m A B c a b r : Nat}

/-- A zero at m/d forces a nearby zero on one of two residues.
For centres d=1 the radius is seven in either game. -/
theorem witness (g : Rank.Star u v) (hd : d = 1 ∨ d = 3 ∨ (u = 2 ∧ d = 2))
    (hm : 108 ≤ m) (dv : d ∣ m) (z : value u v (m/d) = 0) :
    ∃ x, m ≤ x+radius u d ∧ x ≤ m+radius u d ∧ flank (3-u) x m ∧ value u v x = 0 := by
  let k := (m/d-108/d)/6
  let i := (m/d-108/d)%6
  have eq : m = d*6*k+(108+d*i) := by
    unfold k i
    rcases hd with rfl|rfl|⟨_,rfl⟩ <;> omega
  have eq' : m/d = 6*k+(108/d+i) := by
    rcases hd with rfl|rfl|⟨_,rfl⟩ <;> omega
  obtain ⟨hints,ok⟩ := local_verified (i := i) g (by unfold i; omega) hd
  rw [eq'] at z
  apply Classical.byContradiction
  intro no
  apply local_sound g (by omega) z _ ok
  rw [← eq]
  exact fun x lo hi f hz => no ⟨x,lo,hi,f,hz⟩

/-- The centre class cannot carry a zero or a division gate across
a sufficiently deep gap in the two adjacent residues. -/
theorem quiet23 (hm : 108 ≤ m)
    (gap : ∀ x, m ≤ x+31 → x ≤ m+31 → flank 1 x m → value 2 3 x ≠ 0) :
    value 2 3 m ≠ 0 ∧ 0 ∉ divValues 2 3 m := by
  have g : Rank.Star 2 3 := .inr ⟨rfl,rfl⟩
  have block (d : Nat) (hd : d = 1 ∨ d = 2 ∨ d = 3) (dv : d ∣ m) :
      value 2 3 (m/d) ≠ 0 := by
    intro z
    obtain ⟨x,lo,hi,f,hz⟩ := witness g (by omega) hm dv z
    have hw : radius 2 d ≤ 31 := by unfold radius; split <;> decide
    exact gap x (by omega) (by omega) f hz
  refine ⟨by simpa using block 1 (.inl rfl) (by omega),?_⟩
  intro gate
  rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,hz⟩
  · exact block 2 (by decide) hd hz
  exact block 3 (by decide) hd hz

/-- In the first game the same conclusion about division by three
holds at offsets ±2, with a larger neighbourhood. -/
theorem quiet14 (hm : 108 ≤ m)
    (gap : ∀ x, m ≤ x+58 → x ≤ m+58 → flank 2 x m → value 1 4 x ≠ 0) :
    value 1 4 m ≠ 0 ∧ (3 ∣ m → value 1 4 (m/3) ≠ 0) := by
  have g : Rank.Star 1 4 := .inl ⟨rfl,rfl⟩
  have block (d : Nat) (hd : d = 1 ∨ d = 3) (dv : d ∣ m) :
      value 1 4 (m/d) ≠ 0 := by
    intro z
    obtain ⟨x,lo,hi,f,hz⟩ := witness g (by omega) hm dv z
    have hw : radius 1 d ≤ 58 := by unfold radius; split <;> decide
    exact gap x (by omega) (by omega) f hz
  exact ⟨by simpa using block 1 (.inl rfl) (by omega),block 3 (.inr rfl)⟩

private theorem hit (g : Rank.Star u v) (hc : PaperBound u v c)
    (hw : A+c+10 ≤ B) (r : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ x%5 = r%5 ∧
      (value u v x = 0 ∨ 0 ∈ divValues u v x) := by
  apply Classical.byContradiction
  intro no
  have free : Bands.Free u v A B r :=
    fun x lo hi hx gate => no ⟨x,lo,hi,hx,.inr gate⟩
  let m := A+c+6+(r+5-(A+c+6)%5)%5
  have h : A+c+6 ≤ m ∧ m ≤ B ∧ m%5 = r%5 := by unfold m; omega
  exact no ⟨m,by omega,h.2.1,h.2.2,.inl (free.after g hc h.1 h.2.1 h.2.2)⟩

/-- For A ≥ 77 it suffices to have B ≥ A+c+72. -/
theorem pair23 (hc : PaperBound 2 3 c) (hw : max (A+31) 108+c+41 ≤ B) (r : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ flank 1 x r ∧ value 2 3 x = 0 := by
  obtain ⟨m,lo,hi,e,h⟩ := hit (.inr ⟨rfl,rfl⟩) hc
    (A := max (A+31) 108) (B := B-31) (by omega) r
  apply Classical.byContradiction
  intro no
  have q := quiet23 (m := m) (by omega)
    (fun x l r' f z => no ⟨x,by omega,by omega,by unfold flank at *; omega,z⟩)
  exact h.elim q.1 q.2

/-- In the first game, an interval avoiding the two classes must
have a zero at an exact half on the centre progression. -/
theorem pair14 (hc : PaperBound 1 4 c) (hw : max (A+58) 108+c+68 ≤ B) (r : Nat) :
    (∃ x, A ≤ x ∧ x ≤ B ∧ flank 2 x r ∧ value 1 4 x = 0) ∨
    (∃ x, A ≤ 2*x ∧ 2*x ≤ B ∧ (2*x)%5 = r%5 ∧ value 1 4 x = 0) := by
  obtain ⟨m,lo,hi,e,h⟩ := hit (.inl ⟨rfl,rfl⟩) hc
    (A := max (A+58) 108) (B := B-58) (by omega) r
  by_cases yes : ∃ x, A ≤ x ∧ x ≤ B ∧ flank 2 x r ∧ value 1 4 x = 0
  · exact .inl yes
  have q := quiet14 (m := m) (by omega)
    (fun x l r' f z => yes ⟨x,by omega,by omega,by unfold flank at *; omega,z⟩)
  rcases gate_cases (h.resolve_left q.1) with ⟨hd,hz⟩|⟨hd,hz⟩
  · exact .inr ⟨m/2,by omega,by omega,by omega,hz⟩
  exact False.elim (q.2 hd hz)

/-- No two prescribed residues contain all the zeros of a long window. -/
theorem outside_two (hc : PaperBound 2 3 c) (hw : max (A+31) 108+c+41 ≤ B) (a b : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ x%5 ≠ a%5 ∧ x%5 ≠ b%5 ∧ value 2 3 x = 0 := by
  have choose : ∀ i j : Fin 5, ∃ r : Fin 5,
      ¬ flank 1 i r ∧ ¬ flank 1 j r := by unfold flank; decide +kernel
  obtain ⟨r,ha,hb⟩ := choose ⟨a%5,by omega⟩ ⟨b%5,by omega⟩
  change ¬ flank 1 (a%5) r.val at ha
  change ¬ flank 1 (b%5) r.val at hb
  obtain ⟨x,lo,hi,hx,hz⟩ := pair23 hc hw r
  refine ⟨x,lo,hi,?_,?_,hz⟩ <;> unfold flank at * <;> omega

/-- The two complete parent rows eliminate zeros on the indicated
pair in the common sixth row. -/
theorem parents23 (hc : PaperBound 2 3 c)
    (half : Bands.Full 2 3 2 A B a) (third : Bands.Full 2 3 3 A B b)
    (hf : flank 2 a b) : B < A+6*c+900 := by
  apply Nat.lt_of_not_ge
  intro hw
  let r := if (a+2)%5 = b%5 then a+1 else b+1
  let L := A/6+1
  obtain ⟨x,lo,hi,hx,hz⟩ := pair23 hc (A := L) (B := L+c+149) (by omega) r
  have h : (6*x)%5 = a%5 ∨ (6*x)%5 = b%5 := by
    unfold flank at *
    unfold r at hx
    split at hx <;> omega
  unfold L at lo hi
  rcases h with ha|hb
  · have z := half (6*x) (by omega) (by omega) ha (by omega)
    rw [show 6*x/2 = 3*x by omega] at z
    exact quotient_ne (.inr rfl) (by omega) z hz
  have z := third (6*x) (by omega) (by omega) hb (by omega)
  rw [show 6*x/3 = 2*x by omega] at z
  exact quotient_ne (.inl rfl) (by omega) z hz

/-- The residues on rows 1,2,3 are independent and unconstrained. -/
def Three (A B : Nat) : Prop :=
  ∃ r a b, Bands.Full 2 3 1 A B r ∧ Bands.Full 2 3 2 A B a ∧ Bands.Full 2 3 3 A B b

theorem Three.bound (h : Three A B) (hc : PaperBound 2 3 c) :
    B < A+max 7340 (6*c+900) := by
  obtain ⟨r,a,b,top,half,third⟩ := h
  apply Nat.lt_of_not_ge
  intro hw
  have g : Rank.Star 2 3 := .inr ⟨rfl,rfl⟩
  let x := (a+5-r%5)%5
  let y := (b+5-r%5)%5
  have ha : (r+x)%5 = a%5 := by unfold x; omega
  have hb : (r+y)%5 = b%5 := by unfold y; omega
  have sides := LaneGrid.opposite g hc (by omega) top half third ha hb
    (by unfold x; omega) (by unfold y; omega)
  by_cases e : flank 2 a b
  · have := parents23 hc half third e
    omega
  have hxy : ¬ flank 2 x y := by unfold flank at *; omega
  obtain ⟨_,ok⟩ := triple_verified sides hxy
  exact triple_sound (by omega) top (fun m l h e => half m l h (e.trans ha))
    (fun m l h e => third m l h (e.trans hb)) ok

theorem no_bound (h : ∀ w, ∃ A B, A+w ≤ B ∧ Three A B) : ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  obtain ⟨A,B,le,p⟩ := h (max 7340 (6*c+900))
  exact Nat.not_lt_of_ge le (p.bound hc)

end IMark.Long.FlankGap
