import IMark.Research.SevenGridLeft
import IMark.Research.Density

/-!
# From consecutive gaps of five to simultaneous mistakes

With no common win on the four intervening heaps, both games follow
a prescribed pattern. The interior of that pattern supplies the same
arithmetic progression of wrong predictions in both games.
-/

namespace IMark.Long.CommonThin

open SevenGrid SevenGrid.Left Tracks Density

variable {x y L R A N : Nat}

instance : DecidablePred Win := fun _ => by unfold Win Left.A Left.B; infer_instance

def bit (x : Nat) := if Win x then 1 else 0
def wins (A N : Nat) := total bit A N
def window (x : Nat) := wins x 5

theorem bit_eq : bit x=1 ↔ Win x := by simp [bit]

theorem bit_le (x : Nat) : bit x ≤ 1 := by unfold bit; split <;> omega

theorem expand (x : Nat) :
    window x = bit x + (bit (x+1) + (bit (x+2) + (bit (x+3) + bit (x+4)))) := by
  simp [window,wins,total,Nat.add_assoc]

theorem one (x : Nat) : 1 ≤ window x := by
  obtain ⟨y,l,u,h⟩ := gap x
  have p := bit_eq.mpr h
  rw [expand]
  rcases (show y=x ∨ y=x+1 ∨ y=x+2 ∨ y=x+3 ∨ y=x+4 by omega) with
    e|e|e|e|e <;> rw [e] at p <;> omega

def Band (x L : Nat) : Prop := Win x ∧ ∀ j, j<L → Four (x+5*(j+1))

theorem Band.restrict (h : Band x L) (p : R ≤ L) : Band x R :=
  ⟨h.1,fun j l => h.2 j (by omega)⟩

theorem Band.first (h : Band x L) : Pattern 1 4 x (x+5*L) x := by
  intro y l u r
  unfold flank at r
  have s := (h.2 ((y-x)/5) (by omega)).shape (by omega)
  rcases r with r|r
  · rw [show y=x+5*((y-x)/5+1)-1 by omega]
    exact s.2.2.2.1
  · rw [show y=x+5*((y-x)/5+1)-4 by omega]
    exact s.1.1

theorem Band.second (h : Band x L) : Pattern 2 3 x (x+5*L) x := by
  intro y l u r
  unfold flank at r
  have s := (h.2 ((y-x)/5) (by omega)).shape (by omega)
  rcases r with r|r
  · rw [show y=x+5*((y-x)/5+1)-2 by omega]
    exact s.2.2.1.2
  · rw [show y=x+5*((y-x)/5+1)-3 by omega]
    exact s.2.1.2

theorem Band.mistakes (h : Band x (R+9)) : Shared (x+3) R := by
  have pos : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro e
    subst x
    exact h.1.1 (by decide +kernel)
  have common (m t : Nat) (e : m+t*5=x+5+5*R) (l : t ≤ R) : Win m := by
    rw [show m=x+5*(R-t+1) by omega]
    exact (h.2 _ (by omega)).right (by omega)
  apply shared_of_corridors (n := x+5+5*R) (by omega) (by omega)
  · constructor
    · intro m t e l
      apply h.first.no_gate neighbour14 <;> omega
    · exact fun m t e l => (common m t e l).1
  · constructor
    · intro m t e l
      apply h.second.no_gate neighbour23 <;> omega
    · exact fun m t e l => (common m t e l).2

private theorem next (a : Win x) (b : window x = 1) : Four (x+5) := by
  have p := bit_eq.mpr a
  rw [expand] at b
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> intro q <;> have := bit_eq.mpr q
  · rw [show x+5-1=x+4 by omega] at this
    omega
  · rw [show x+5-2=x+3 by omega] at this
    omega
  · rw [show x+5-3=x+2 by omega] at this
    omega
  · rw [show x+5-4=x+1 by omega] at this
    omega

private theorem build (a : Win x) (h : ∀ j, j<L → window (x+5*j)=1) : Band x L := by
  refine ⟨a,?_⟩
  intro j l
  have win : Win (x+5*j) := by
    induction j with
    | zero => simpa using a
    | succ j ih =>
      rw [show x+5*(j+1)=x+5*j+5 by omega]
      exact (next (ih (by omega)) (h j (by omega))).right (by omega)
  rw [show x+5*(j+1)=x+5*j+5 by omega]
  exact next win (h j l)

theorem locate (h : ∀ x, A ≤ x → x < A+5*L → window x=1) :
    ∃ x, A ≤ x ∧ x ≤ A+4 ∧ Band x L := by
  obtain ⟨x,l,u,a⟩ := gap A
  exact ⟨x,l,u,build a fun j b => h _ (by omega) (by omega)⟩

end IMark.Long.CommonThin
