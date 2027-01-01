import IMark.Research.Transfer14FrontEightBook1
import IMark.Research.Transfer14FrontEightBook3
import IMark.Research.Transfer14FrontEightCompact
import IMark.Research.Transfer14FrontEightModel

/-!
# From the three tests to a protected label

In an admissible window the signal says that the previous multiple
of five is a zero. It propagates to a sixth and a twelfth of the heap.
A five-by-five square of signals selects offsets (2,2,3) or (3,3,2)
in the three rows at n, n/2 and n/3 respectively.
-/

namespace IMark.Long.Train.Eight

open Rank.Transfer.Check Tracks Cone ProtectedGrid

def Signal (n : Nat) : Prop := value 1 4 (n-5) = 0
def Good (n : Nat) : Prop := ∃ x : Model, n = X x.h

def Choice (n a b : Nat) : Prop :=
  value 1 4 (n+a) = 0 ∧ value 1 4 (n/2+a) = 0 ∧ value 1 4 (n/3+b) = 0

def label (n : Nat) := if value 1 4 (n+2) = 0 then n+2 else n+3

def basis : Basis := ⟨1,1,2,1,by decide⟩

abbrev CheckPush := ∀ f : Env, (∀ i, Holds f (packed i)) → False

namespace Model

variable (x : Model) {r d : Nat}

private theorem seed (hr : r < 56) :
    x.env (p r 205) = true ↔ Signal (Q (X x.h) (r/8) (r%8)) := by
  rw [x.bit hr (by decide)]
  unfold Signal
  rw [show Q (X x.h) (r/8) (r%8)+205-210 = Q (X x.h) (r/8) (r%8)-5 by omega]

private theorem offset (hr : r < 56) (hd : d ≤ 3) :
    x.env (p r (210+d)) = true ↔ value 1 4 (Q (X x.h) (r/8) (r%8)+d) = 0 := by
  rw [x.bit hr (by omega)]
  rw [show Q (X x.h) (r/8) (r%8)+(210+d)-210 = Q (X x.h) (r/8) (r%8)+d by omega]

theorem start (z : value 1 4 (X x.h) = 0) : Signal (X x.h) := by
  have left := x.seed (r := 0) (by decide)
  have here := x.offset (r := 0) (d := 0) (by decide) (by decide)
  simp only [Nat.zero_div,Nat.zero_mod,Q.base,Nat.add_zero] at left here
  apply Classical.byContradiction
  intro no
  apply Test1.impossible (f := x.env)
  intro t
  apply x.parts
  · intro j
    by_cases ej : j = 1
    · simp [roots,ej,env]
    by_cases hj : j = 0
    · simpa [roots,hj] using here.mpr z
    simpa [roots,ej,hj] using Bool.eq_false_iff.mpr (mt left.mp no)
  · intro i j
    simp [signs]

theorem push (checked : CheckPush) (s : Signal (X x.h)) :
    Signal (Q (X x.h) 1 1) ∧ Signal (Q (X x.h) 2 1) := by
  have left := x.seed (r := 0) (by decide)
  simp only [Nat.zero_div,Nat.zero_mod,Q.base] at left
  have result : x.env (p 9 205) = true ∧ x.env (p 17 205) = true := by
    apply Classical.byContradiction
    intro no
    apply checked x.env
    apply packed_ok
    apply x.parts
    · intro j
      by_cases ej : j = 1
      · simp [roots,ej,env]
      by_cases hj : j = 0
      · simpa [roots,hj] using left.mpr s
      simp [roots,ej,hj]
      grind
    · intro i j
      simp [signs]
  exact ⟨(x.seed (r := 9) (by decide)).mp result.1,(x.seed (r := 17) (by decide)).mp result.2⟩

private theorem avoid (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3)
    (no : ¬ Choice (X x.h) a b) :
    x.env (p 0 (210+a)) = false ∨ x.env (p 8 (210+a)) = false ∨
    x.env (p 1 (210+b)) = false := by
  have top := x.offset (r := 0) (d := a) (by decide) ha
  have half := x.offset (r := 8) (d := a) (by decide) ha
  have third := x.offset (r := 1) (d := b) (by decide) hb
  simp [Q] at top half third
  unfold Choice at no
  grind

theorem choose (h : Box Signal (X x.h) 4 4) : Choice (X x.h) 2 3 ∨ Choice (X x.h) 3 2 := by
  apply Classical.byContradiction
  intro no
  apply Test3.impossible (f := x.env)
  intro t
  apply x.parts
  · intro j
    by_cases e : j = 1 <;> simp [roots,e,env]
  · intro i j
    unfold signs
    rw [ite_eq_left rfl]
    split
    · split
      · rename_i hi
        apply holds_pos.mpr
        exact (x.seed (by omega)).mpr (h (i/8) (i%8) (by omega) (by omega))
      · exact holds_top
    split
    · simp only [holds_union,holds_neg,or_assoc]
      exact x.avoid 2 3 (by decide) (by decide) (fun v => no (.inl v))
    · simp only [holds_union,holds_neg,or_assoc]
      exact x.avoid 3 2 (by decide) (by decide) (fun v => no (.inr v))

end Model

private theorem at_label {n t : Nat} (h : value 1 4 (n+t) = 0) (ht : t = 2 ∨ t = 3) :
    label n = n+t := by
  unfold label
  rcases ht with rfl|rfl
  · exact ite_eq_left h
  apply ite_eq_right
  intro g
  exact add_u_ne (by decide) g h

private theorem lane {n t : Nat} (h : value 1 4 (n+t) = 0) (ht : t ≤ 4) :
    Lane 1 4 n 4 (n+t) := by
  intro x lo hi eq
  rwa [show x = n+t by omega]

def test (checked : CheckPush) : Test 1 4 where
  basis := basis
  width := 4
  good := Good
  signal := Signal
  origin := id
  label := label
  start := by
    rintro _ ⟨x,rfl⟩ z
    exact x.start z
  push := by
    rintro _ ⟨x,rfl⟩ s
    exact x.push checked s
  select := by
    rintro _ ⟨x,rfl⟩ h
    have div : 6 ∣ X x.h := by unfold X; omega
    rcases x.choose h with ⟨za,zb,zc⟩|⟨za,zb,zc⟩
    · rw [at_label za (by decide),at_label zb (by decide),at_label zc (by decide)]
      exact ⟨lane za (by decide),rfl,rfl,by unfold flank; omega,by unfold flank; omega⟩
    · rw [at_label za (by decide),at_label zb (by decide),at_label zc (by decide)]
      exact ⟨lane za (by decide),rfl,rfl,by unfold flank; omega,by unfold flank; omega⟩

end IMark.Long.Train.Eight
