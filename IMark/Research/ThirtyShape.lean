import IMark.Research.Quad
import IMark.Research.ThirtyModel
import IMark.Research.ThirtyOutBook14
import IMark.Research.ThirtyOutBook23
import IMark.Research.ThirtyLowBook14
import IMark.Research.ThirtyLowBook23

/-!
# Classifying thirty-periodic intervals in the actual games

There are ten possible words in absolute coordinates. If the
one-score bit is also thirty-periodic only the first five remain.
Within this first group a whole progression is free of zero-valued
division options in the interior.
-/

namespace IMark.Long.ThirtyPattern

open Matching Density

variable {u v a b k l p q r x y : Nat}

/-- Periodicity for the indicator of a particular score, endpoints included. -/
def Level (u v a b p l : Nat) : Prop :=
  ∀ m, a ≤ m → m+p ≤ b → (value u v m = l ↔ value u v (m+p) = l)

/-- The word is read in absolute coordinates. -/
def Shape (u v a b q : Nat) : Prop :=
  ∀ x, a ≤ x → x ≤ b → (value u v x = 0 ↔ pattern u v q x = true)

private theorem level_shift (h : Level u v a b 30 l) (hx : a ≤ x)
    (hi : x+30*k ≤ b) : value u v x = l ↔ value u v (x+30*k) = l := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at hi ⊢
    exact (ih (by omega)).trans (h _ (by omega) hi)

private theorem same (h : Segment u v a b 30) (hx : a ≤ x) (xx : x ≤ b)
    (hy : a ≤ y) (yy : y ≤ b) (eq : x%30 = y%30) :
    value u v x = 0 ↔ value u v y = 0 := by
  have f := PeriodCopy.agree (s := x%30) (i := x/30) (j := y/30) h
    (by omega) (by omega) (by omega) (by omega)
  rwa [show x%30+x/30*30 = x by omega,show x%30+y/30*30 = y by omega] at f

private theorem test {L : Nat} (g : Row u v) (one : L = 1 ∨ L = 2)
    (lo : a ≤ 1296*k) (hi : 1296*k+width L-1 ≤ b)
    (h : ∀ l, l < L → Level u v a b 30 l) :
    ∃ q, q < limit L ∧ Matches u v k q ∧ (L = 1 → q < 5 → Free u v k q) := by
  apply Classical.byContradiction
  intro nope
  have fold (l : Nat) (hl : l < L) (t : Nat) (ht : t < width L) :
      value u v (1296*k+t%30) = l ↔ value u v (1296*k+t) = l := by
    have s := level_shift (h l hl) (x := 1296*k+t%30) (k := t/30) (by omega) (by omega)
    rwa [show 1296*k+t%30+30*(t/30) = 1296*k+t by omega] at s
  have fail (q : Nat) (hq : q < limit L) (mat : Matches u v k q) :
      L = 1 ∧ q < 5 ∧ ¬Free u v k q := by
    have cannot : ¬ (L = 1 → q < 5 → Free u v k q) := fun yes => nope ⟨q,hq,mat,yes⟩
    grind
  have w : Board u v L k := by
    unfold Row at g
    exact ⟨by omega,by omega,by omega,one,fold,fail⟩
  rcases one with rfl|rfl <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Out.impossible14 w.satisfies
  · exact Out.impossible23 w.satisfies
  · exact Low.impossible14 w.satisfies
  exact Low.impossible23 w.satisfies

def phase (k q : Nat) := if q < 5 then (q+5-k%5)%5 else 5+(q+k)%5

theorem pattern_congr (hq : q < 10) (h : x%30 = y%30) :
    pattern u v q x = pattern u v q y := by
  unfold pattern
  split
  · rw [show (x+6*q)%30 = (y+6*q)%30 by omega]
  rw [show (x+10-q)%5 = (y+10-q)%5 by omega]

private theorem translate (hq : q < 10) (t : Nat) :
    pattern u v (phase k q) (1296*k+t) = pattern u v q t := by
  unfold pattern phase
  by_cases small : q < 5
  · simp only [ite_eq_left small,ite_eq_left (show (q+5-k%5)%5 < 5 by omega)]
    rw [show (1296*k+t+6*((q+5-k%5)%5))%30 = (t+6*q)%30 by omega]
  simp only [ite_eq_right small,ite_eq_right (show ¬ 5+(q+k)%5 < 5 by omega)]
  rw [show (1296*k+t+10-(5+(q+k)%5))%5 = (t+10-q)%5 by omega]

private theorem absolute (h : Segment u v a b 30) (lo : a ≤ 1296*k)
    (hi : 1296*k+29 ≤ b) (hq : q < 10) (hm : Matches u v k q) :
    Shape u v a b (phase k q) := by
  intro x lower upper
  let t := (x+30-(1296*k)%30)%30
  have bound : t < 30 := by unfold t;omega
  have eq : x%30 = (1296*k+t)%30 := by unfold t;omega
  have pq : phase k q < 10 := by unfold phase;split <;> omega
  rw [same h lower upper (by omega) (by omega) eq,hm _ bound,
    pattern_congr (u := u) (v := v) pq eq,translate hq]

/-- Ten possible phases. A long interval always includes an aligned test. -/
theorem classify (g : Row u v) (h : Segment u v a b 30) (long : a+2734 ≤ b) :
    ∃ q, q < 10 ∧ Shape u v a b q := by
  obtain ⟨q,hq,hm,_⟩ := test (a := a) (b := b) (L := 1) (k := (a+1295)/1296) g (.inl rfl)
    (by omega) (by change 1296*((a+1295)/1296)+1440-1 ≤ b;omega)
    (by intro l hl;rw [show l=0 by omega];exact h)
  change q < 10 at hq
  exact ⟨phase ((a+1295)/1296) q,by unfold phase; split <;> omega,absolute h (by omega) (by omega) hq hm⟩

/-- An independent, shorter test if scores zero and one both repeat. -/
theorem low (g : Row u v) (h : Segment u v a b 30) (one : Level u v a b 30 1)
    (long : a+1774 ≤ b) : ∃ q, q < 5 ∧ Shape u v a b q := by
  have test' (l : Nat) (hl : l < 2) : Level u v a b 30 l := by
    rcases (by omega : l = 0 ∨ l = 1) with rfl|rfl
    · exact h
    exact one
  obtain ⟨q,hq,hm,_⟩ := test (a := a) (b := b) (k := (a+1295)/1296) g (.inr rfl)
    (by omega) (by change 1296*((a+1295)/1296)+480-1 ≤ b;omega) test'
  change q < 5 at hq
  refine ⟨phase ((a+1295)/1296) q,?_,absolute h (by omega) (by omega) (by omega) hm⟩
  unfold phase
  rw [ite_eq_left hq]
  omega

private theorem locate (long : a+29 ≤ b) (t : Nat) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ x%30 = t%30 :=
  ⟨a+(t+30-a%30)%30,by omega,by omega,by omega⟩

private theorem distinct (g : Row u v) (q r : Fin 10)
    (h : ∀ t : Fin 30, pattern u v q.val t.val = pattern u v r.val t.val) :
    q.val = r.val := by
  revert h q r
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem allowed (g : Row u v) (q : Fin 10) (p : Fin 30)
    (h : ∀ t : Fin 30, pattern u v q.val t.val = pattern u v q.val (t.val+p.val)) :
    5 ∣ p.val ∧ (q.val < 5 → p.val = 0) := by
  revert h q p
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem Shape.unique (s : Shape u v a b q) (s' : Shape u v a b r)
    (g : Row u v) (hq : q < 10) (hr : r < 10) (long : a+29 ≤ b) : q = r := by
  apply distinct g ⟨q,hq⟩ ⟨r,hr⟩
  intro t
  obtain ⟨x,lo,hi,eq⟩ := locate long t.val
  dsimp only
  rw [← pattern_congr hq eq,← pattern_congr hr eq]
  exact Bool.eq_iff_iff.mpr ((s x lo hi).symm.trans (s' x lo hi))

theorem Shape.divisors (s : Shape u v a b q) (g : Row u v) (hq : q < 10)
    (h : Segment u v a b p) (long : a+p+29 ≤ b) : 5 ∣ p ∧ (q < 5 → 30 ∣ p) := by
  have step (t : Fin 30) : pattern u v q t.val = pattern u v q (t.val+p%30) := by
    obtain ⟨x,lo,hi,eq⟩ := locate (a := a) (b := b-p) (by omega) t.val
    rw [← pattern_congr hq eq,← pattern_congr hq
      (show (x+p)%30 = (t.val+p%30)%30 by omega)]
    apply Bool.eq_iff_iff.mpr
    exact (s x lo (by omega)).symm.trans ((h _ lo (by omega)).trans (s _ (by omega) (by omega)))
  have hh := allowed g ⟨q,hq⟩ ⟨p%30,by omega⟩ step
  dsimp only at hh
  omega

private theorem silent (g : Row u v) (q : Fin 5) (x : Fin 30)
    (h : x.val%5 = slot u q.val) : pattern u v q.val x.val = false := by
  revert h q x
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem Shape.hit (s : Shape u v a b q) (g : Row u v) (hq : q < 5)
    (lo : a ≤ x) (hi : x ≤ b) (e : x%5 = slot u q) : value u v x ≠ 0 := by
  have hz := silent g ⟨q,hq⟩ ⟨x%30,by omega⟩ (by dsimp only;omega)
  dsimp only at hz
  rw [pattern_congr (by omega : q < 10) (show x%30%30 = x%30 by omega)] at hz
  exact fun h => (by have := (s _ lo hi).mp h;grind)

/-- Every interior member of the indicated residue has no division
move to a losing heap, even if there is such a move elsewhere in the word. -/
theorem Shape.clear (s : Shape u v a b q) (g : Row u v) (hq : q < 5)
    (h : Segment u v a b 30) (lo : a+1355 ≤ x) (hi : x+1379 ≤ b)
    (e : x%5 = slot u q) : 0 ∉ divValues u v x := by
  let k := (x-60)/1296
  have low : a ≤ 1296*k := by unfold k;omega
  have high : 1296*k+1439 ≤ b := by unfold k;omega
  obtain ⟨r,hr,hm,hf⟩ := test (a := a) (b := b) (k := k) g (.inl rfl)
    low (by change 1296*k+1440-1 ≤ b;omega) (by intro l hl;rw [show l=0 by omega];exact h)
  change r < 10 at hr
  have all := absolute h low (by omega) hr hm
  have eq := s.unique all g (by omega) (by unfold phase;split <;> omega) (by omega)
  have small : r < 5 := by unfold phase at eq;split at eq <;> omega
  unfold phase at eq
  rw [ite_eq_left small] at eq
  have rem : x%5 = (1296*k+slot u r)%5 := by
    unfold slot at e ⊢
    split <;> split at e <;> omega
  let i := (x-1296*k-60)/5
  have size : i < 260 := by unfold i k;omega
  have same : 1296*k+step u r i = x := by
    have : slot u r < 5 := Nat.mod_lt _ (by decide)
    unfold step i
    have lower : 1296*k+60 ≤ x := by unfold k;omega
    omega
  have use := hf rfl small i size
  rwa [same] at use

theorem Shape.five (s : Shape u v a b q) (large : 5 ≤ q) (hq : q < 10) :
    Segment u v a b 5 := by
  intro x lo hi
  rw [s _ lo (by omega),s _ (by omega) hi]
  simp only [pattern,ite_eq_right (by omega : ¬q < 5),
    show (x+5+10-q)%5 = (x+10-q)%5 by omega]

/-- Almost the entire length of a repeated word is a lower bound on
the required delay. The end corrections do not depend on the start. -/
theorem bound {c : Nat} (g : Row u v) (h : Segment u v a b 30)
    (hc : PaperBound u v c) : b+v ≤ a+c+2742 := by
  have pos : 0 < u ∧ u < v ∧ u+v = 5 := by unfold Row at g;omega
  have hc₀ := hc.1
  by_cases long : a+2738 ≤ b
  · obtain ⟨q,hq,s⟩ := classify g h (by omega)
    by_cases sparse : q < 5
    · let n := a+1355+(slot u q+5-(a+1355)%5)%5
      let k := (b-1379-n)/5
      have lo : a+1355 ≤ n := by unfold n;omega
      have hi : n ≤ a+1359 := by unfold n;omega
      have rem : n%5 = slot u q := by
        have : slot u q < 5 := Nat.mod_lt _ (by decide)
        unfold n
        omega
      have high : n+k*5+1379 ≤ b := by unfold k;omega
      have free (j : Nat) (_ : 0 < j) (hj : j ≤ k) :
          0 ∉ divValues u v (n+j*(u+v)) := by
        rw [pos.2.2]
        exact s.clear g sparse h (by omega) (by omega) (by omega)
      have last : value u v (n+k*(u+v)) ≠ 0 := by
        rw [pos.2.2]
        exact s.hit g sparse (by omega) (by omega) (by omega)
      have t := Tracks.track_bound pos.1 pos.2.1 hc (by omega) free last
      rw [pos.2.2] at t
      unfold k at t
      omega
    have := (s.five (by omega) hq).unit_short g (by decide) hc
    omega
  omega

end IMark.Long.ThirtyPattern
