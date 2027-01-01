import IMark.Research.Edge14Model
import IMark.Research.Sparse

/-!
# Two parity-dependent boundary signals for subtractions 1 and 4

Here W(n) is the weight at n−5. Once W(n) reaches 124, a losing
centre forces a pair of losing heaps. The pair is selected by the
parity of n. Either pair is inherited by the exact third and
excludes divisibility of n by eight.
-/

namespace IMark.Long.Edge14

open Rank.Transfer.Check OffsetGrid
open Edge23 (d)

variable {n t : Nat}

private def bits := 0xa4a50942929425294a5294a5294a5294a5094a5294a5294a509429294a4a14a5294290a52850a5294a5294a10a429285290a4a14294a142828285294a4a5292850a4290a5294a5294a5294a5294a5294a528524a509294a4a5094292942850a42529290a5284a4294a1429094a5294250a4a149429285290a490a5294a4a10a5

/-- Each entry stores a multiplier and one small losing heap. -/
private def anchor (x : Nat) : Nat × Nat :=
  if x < 600 then
    ([(1,0),(3,2),(1,2),(4,2),(1,19)][x%5]?).getD (0,0)
  else
    (1,([595,586,517,598,579][x%5]?).getD 0)

set_option maxRecDepth 4096 in
private theorem small_cover : ∀ x : Fin 1024, 30 ≤ x.val →
    let (d,m) := anchor x.val
    1 ≤ d ∧ d ≤ 4 ∧ m < 1024 ∧ bits.testBit m = true ∧
      d*m+(x.val-d*m)/5*5 = x.val ∧ (x.val-d*m)/5 < 120 := by
  decide +kernel

theorem large (hw : 124 ≤ W n) : 1024 ≤ n := by
  apply Nat.le_of_not_gt
  intro small
  have size := weight_le 1 4 (n-5)
  unfold W at hw
  have check := small_cover ⟨n-5,by omega⟩ (by dsimp;omega)
  dsimp only at check
  obtain ⟨d,m,e⟩ := (anchor (n-5)).casesOn (motive := fun p => ∃ d m, p=(d,m))
    (fun d m => ⟨d,m,rfl⟩)
  rw [e] at check
  obtain ⟨lo,hi,short,bit,eq,le⟩ := check
  have book := Sparse.base_sound (u := 1) (v := 4) (n := 1024) (x := bits)
    (by decide) (by decide) (by decide +kernel)
  have z : Z m := by simpa using (book m short).mp bit
  have f : Factor d := by
    rcases (by omega : d=1 ∨ d=2 ∨ d=3 ∨ d=4) with rfl|rfl|rfl|rfl
    · exact .one
    · exact Factor.one.two
    · exact Factor.one.three
    exact Factor.one.two.two
  have := factor_bound (by decide) (by decide) rfl z f eq
  omega

private def error (n : Nat) : Nat → Prop
  | 1 => Hit n 0 0 2 ∧ Hit n 1 0 4 ∧ n%8 = 0
  | 2 => Hit n 0 0 0 ∧ n%2 = 0 ∧ ¬ Hit n 0 0 2
  | 3 => Hit n 0 0 0 ∧ n%2 = 0 ∧ ¬ Hit n 1 0 4
  | 4 => Hit n 0 0 0 ∧ n%2 = 1 ∧ ¬ Hit n 0 0 3
  | 5 => Hit n 0 0 0 ∧ n%2 = 1 ∧ ¬ Hit n 1 0 1
  | 6 => Hit n 0 0 2 ∧ Hit n 1 0 4 ∧ ¬ Hit n 0 1 6
  | 7 => Hit n 0 0 2 ∧ Hit n 1 0 4 ∧ ¬ Hit n 1 1 12
  | 8 => Hit n 0 0 3 ∧ Hit n 1 0 1 ∧ ¬ Hit n 0 1 9
  | 9 => Hit n 0 0 3 ∧ Hit n 1 0 1 ∧ ¬ Hit n 1 1 3
  | 10 => Hit n 0 0 2 ∧ Hit n 1 0 4 ∧ Hit n 1 0 0
  | 11 => Hit n 0 0 2 ∧ Hit n 1 0 4 ∧ Hit n 2 0 8
  | 12 => n%4=2 ∧ Hit n 1 1 12 ∧ ¬ Hit n 1 0 4
  | 13 => Hit n 0 1 6 ∧ Hit n 1 0 4 ∧ ¬ Hit n 0 0 2
  | 14 => n%4=3 ∧ Hit n 1 1 3 ∧ ¬ Hit n 1 0 1
  | 15 => Hit n 0 1 9 ∧ Hit n 1 1 3 ∧ ¬ Hit n 0 0 3
  | _ => False

set_option maxHeartbeats 600000 in
private theorem no_error (hw : 124 ≤ W n) (t : Nat) (ht : 1 ≤ t ∧ t ≤ 15) (e : error n t) :
    False := by
  let w : Witness := ⟨n,large hw,hw,t⟩
  apply w.absurd
  refine ⟨ht,fun q => ?_⟩
  change Holds w.env (req t q)
  have read (i j r : Nat) (hj : j ≤ 4) (hr : r < 1024) :
      w.env (p i j r) = decide (Hit n i j r) := w.read hj hr
  have clk (i r : Nat) (hi : i ≤ 5) :
      w.env (a i r) = decide (n%2^i = r%2^i) := w.ca hi r
  rcases (by omega : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨
      t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15)
    with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a
  all_goals
    rw [a] at e ⊢
    rw [error] at e
    rcases (by omega : q=0 ∨ q=1 ∨ (q≠0 ∧ q≠1)) with b|b|⟨b,c⟩
    all_goals
      simp (disch := decide) [req, *] <;> grind

def EvenPair (n : Nat) := Hit n 0 0 2 ∧ Hit n 1 0 4
def OddPair (n : Nat) := Hit n 0 0 3 ∧ Hit n 1 0 1
def Signal (n : Nat) := EvenPair n ∨ OddPair n

theorem signal_iff (h : 4 ≤ n) :
    Signal n ↔ (2 ∣ n ∧ Z (n-2) ∧ Z ((n-4)/2)) ∨
      (¬2 ∣ n ∧ Z (n-3) ∧ Z ((n-1)/2)) := by
  simp only [Signal,EvenPair,OddPair,Hit,d,Nat.pow_zero,Nat.pow_one,
    Nat.mul_one,Nat.one_dvd,Nat.div_one,true_and]
  rw [show 2 ∣ n-4 ↔ 2 ∣ n by omega,show 2 ∣ n-1 ↔ ¬2 ∣ n by omega]
  grind

theorem signal (h : 124 ≤ W n) (z : Z n) : Signal n := by
  have hit : Hit n 0 0 0 := by simpa [Hit,d] using z
  by_cases even : n%2 = 0
  · exact .inl ⟨Classical.byContradiction fun x =>
      no_error h 2 (by decide) ⟨hit,even,x⟩,
      Classical.byContradiction fun x => no_error h 3 (by decide) ⟨hit,even,x⟩⟩
  exact .inr ⟨Classical.byContradiction fun x =>
    no_error h 4 (by decide) ⟨hit,by omega,x⟩,
    Classical.byContradiction fun x => no_error h 5 (by decide) ⟨hit,by omega,x⟩⟩

theorem Signal.off (p : Signal n) (h : 124 ≤ W n) : ¬8 ∣ n := by
  intro dv
  rcases p with a|a
  · exact no_error h 1 (by decide) ⟨a.1,a.2,by omega⟩
  have odd : 2 ∣ n-1 := a.2.1
  have := large h
  omega

theorem Signal.third (p : Signal n) (h : 124 ≤ W n) : 3 ∣ n ∧ Signal (n/3) := by
  have sz := large h
  rcases p with e|o
  · have a : Hit n 0 1 6 := Classical.byContradiction fun x =>
      no_error h 6 (by decide) ⟨e.1,e.2,x⟩
    have b : Hit n 1 1 12 := Classical.byContradiction fun x =>
      no_error h 7 (by decide) ⟨e.1,e.2,x⟩
    change 3 ∣ n-6 ∧ Z ((n-6)/3) at a
    change 6 ∣ n-12 ∧ Z ((n-12)/6) at b
    refine ⟨by omega,(signal_iff (by omega : 4 ≤ n/3)).mpr (.inl ⟨by omega,?_,?_⟩)⟩
    · rw [show n/3-2=(n-6)/3 by omega]
      exact a.2
    rw [show (n/3-4)/2=(n-12)/6 by omega]
    exact b.2
  have a : Hit n 0 1 9 := Classical.byContradiction fun x =>
    no_error h 8 (by decide) ⟨o.1,o.2,x⟩
  have b : Hit n 1 1 3 := Classical.byContradiction fun x =>
    no_error h 9 (by decide) ⟨o.1,o.2,x⟩
  change 3 ∣ n-9 ∧ Z ((n-9)/3) at a
  change 6 ∣ n-3 ∧ Z ((n-3)/6) at b
  refine ⟨by omega,(signal_iff (by omega : 4 ≤ n/3)).mpr (.inr ⟨by omega,?_,?_⟩)⟩
  · rw [show n/3-3=(n-9)/3 by omega]
    exact a.2
  rw [show (n/3-1)/2=(n-3)/6 by omega]
  exact b.2

/-- On the two specified residue classes the exact-third rule
is reversible. No weight assumption on the third is needed. -/
theorem from_third (h : 124 ≤ W n) (r : n%4=2 ∨ n%4=3) (dv : 3 ∣ n)
    (p : Signal (n/3)) : Signal n := by
  have sz := large h
  rcases (signal_iff (by omega : 4 ≤ n/3)).mp p with ⟨even,z,y⟩|⟨odd,z,y⟩
  · have a : Hit n 0 1 6 := by
      change 3 ∣ n-6 ∧ Z ((n-6)/3)
      rw [show (n-6)/3=n/3-2 by omega]
      exact ⟨by omega,z⟩
    have b : Hit n 1 1 12 := by
      change 6 ∣ n-12 ∧ Z ((n-12)/6)
      rw [show (n-12)/6=(n/3-4)/2 by omega]
      exact ⟨by omega,y⟩
    have c : Hit n 1 0 4 := Classical.byContradiction fun no =>
      no_error h 12 (by decide) ⟨by omega,b,no⟩
    exact .inl ⟨Classical.byContradiction fun no => no_error h 13 (by decide) ⟨a,c,no⟩,c⟩
  have a : Hit n 0 1 9 := by
    change 3 ∣ n-9 ∧ Z ((n-9)/3)
    rw [show (n-9)/3=n/3-3 by omega]
    exact ⟨by omega,z⟩
  have b : Hit n 1 1 3 := by
    change 6 ∣ n-3 ∧ Z ((n-3)/6)
    rw [show (n-3)/6=(n/3-1)/2 by omega]
    exact ⟨by omega,y⟩
  exact .inr ⟨Classical.byContradiction fun no => no_error h 15 (by decide) ⟨a,b,no⟩,
    Classical.byContradiction fun no => no_error h 14 (by decide) ⟨by omega,b,no⟩⟩

theorem Signal.half (p : Signal n) (h : 124 ≤ W n) (dv : 2 ∣ n) : ¬ Z (n/2) := by
  rcases p with a|a
  · intro z
    exact no_error h 10 (by decide) ⟨a.1,a.2,by simpa [Hit,d,dv] using z⟩
  have odd : 2 ∣ n-1 := a.2.1
  have := large h
  omega

open Tracks

/-- Adjacent dyadic rows cannot simultaneously carry a signal.
The lower row need not itself have high weight. -/
theorem Signal.separate (p : Signal (2*n)) (h : 124 ≤ W (2*n)) : ¬ Signal n := by
  have sz := large h
  rcases p with a|a
  · intro q
    rcases (signal_iff (by omega : 4 ≤ n)).mp q with ⟨e,_,z⟩|⟨_,z,_⟩
    · apply no_error h 11 (by decide)
      refine ⟨a.1,a.2,?_⟩
      change 4 ∣ 2*n-8 ∧ Z ((2*n-8)/4)
      rw [show (2*n-8)/4=(n-4)/2 by omega]
      exact ⟨by omega,z⟩
    have r : Z ((2*n-4)/2) := a.2.2
    rw [show (2*n-4)/2=n-3+1 by omega] at r
    exact add_u_ne (by decide) z r
  have odd : 2 ∣ 2*n-1 := a.2.1
  omega

/-- The half and both subtraction options are excluded. Only
the third can block a zero at the centre. -/
theorem Signal.flip (p : Signal n) (h : 124 ≤ W n) : Z n ↔ ¬ Z (n/3) := by
  have sz := large h
  have dv := (p.third h).1
  constructor
  · intro z
    exact quotient_ne (.inr rfl) (by omega : 0 < n/3)
      (by rwa [Nat.mul_div_cancel' dv] : Z (3*(n/3)))
  intro off
  have options : ¬Z (n-4) ∧ ¬Z (n-1) := by
    rcases (signal_iff (by omega : 4 ≤ n)).mp p with ⟨e,a,b⟩|⟨o,a,b⟩
    · constructor
      · intro z
        apply quotient_ne (.inl rfl) (by omega) _ b
        rwa [show 2*((n-4)/2)=n-4 by omega]
      rw [show n-1=n-2+1 by omega]
      exact add_u_ne (by decide) a
    constructor
    · rw [show n-4=n-3-1 by omega]
      exact sub_u_ne (by decide) (by omega) a
    intro z
    apply quotient_ne (.inl rfl) (by omega) _ b
    rwa [show 2*((n-1)/2)=n-1 by omega]
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨options.1,options.2,?_⟩
  intro gate
  rcases gate_cases gate with ⟨e,z⟩|⟨_,z⟩
  · exact p.half h e z
  exact off z

theorem centre (h : 124 ≤ W n) : Z n ↔ Signal n ∧ ¬Z (n/3) :=
  ⟨fun z => ⟨signal h z,((signal h z).flip h).mp z⟩,fun p => (p.1.flip h).mpr p.2⟩

end IMark.Long.Edge14
