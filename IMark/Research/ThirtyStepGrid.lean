import IMark.Research.ThirtyStepCount
import IMark.Research.GrowthSamples

/-!
# A common phase on rectangular arrays of period-thirty intervals

At each vertex x·2^i·3^j observe the next 2735 heaps, including the
vertex. If all the outcome windows have period thirty, then every
window except possibly the top corner has period five. The centre
residues are obtained by multiplying a single residue by 2^i·3^j.

Arbitrarily large such arrays are equivalent to unbounded projection
weights. In one direction the doubled rows force maximal counts on
a smaller square. In the other direction use ordinary outcome windows.
-/

namespace IMark.Long.ThirtyStep

open ThirtyPattern Matching Density GrowthSquare

variable {u v x n i j I J k p : Nat}

theorem Word.ten (h : Word u v n p) (ord : 5 ≤ p) (g : Row u v) :
    count u v n 10 = 4 := by
  have tall := h.shape.count_blocks g h.label (Nat.le_refl n)
    (by omega : n + 30*1 ≤ n+2734+1)
  rw [mass,ite_eq_right (by omega : ¬p<5),Nat.mul_one,Nat.mul_one] at tall
  have a := ten_max g n
  have b := ten_max g (n+10)
  have c := ten_max g (n+20)
  have pieces : count u v n 30 = count u v n 10 + count u v (n+10) 10 +
      count u v (n+20) 10 := by
    unfold count
    rw [show 30=20+10 by rfl,total_add,show 20=10+10 by rfl,total_add (mark u v) n 10 10]
  omega

def Sheet (u v x I J : Nat) : Prop :=
  ∀ i j, i ≤ I → j ≤ J → Period u v (place x i j)

noncomputable def index (u v n : Nat) := by
  classical
  exact if h : ∃ p, Word u v n p then Classical.choose h else 0

noncomputable def angle (u v n : Nat) : Nat := centre (index u v n)

theorem Sheet.read (h : Sheet u v x I J) (g : Row u v) (hi : i ≤ I) (hj : j ≤ J) :
    Word u v (place x i j) (index u v (place x i j)) := by
  have point := word g (h i j hi hj)
  rw [index,dite_eq_left point]
  exact Classical.choose_spec point

theorem Sheet.horizontal (h : Sheet u v x I J) (g : Row u v) (hi : i < I) (hj : j ≤ J) :
    5 ≤ index u v (place x i j) ∧
    angle u v (place x (i+1) j) = (2*angle u v (place x i j))%5 := by
  have next := h.read g hi hj
  have eq := up_two x i j
  rw [eq] at next ⊢
  exact (h.read g (Nat.le_of_lt hi) hj).double next g

/-- Including the right edge below the top corner. -/
theorem Sheet.ordinary (h : Sheet u v x I J) (g : Row u v) (width : 0<I)
    (hi : i ≤ I) (hj : j ≤ J) (inside : i<I ∨ j<J) :
    5 ≤ index u v (place x i j) := by
  by_cases before : i<I
  · exact (h.horizontal g before hj).1
  obtain ⟨a,rfl⟩ : ∃ a, i=a+1 := ⟨i-1,by omega⟩
  have small : a ≤ I := by omega
  have up : j+1 ≤ J := by omega
  have base := h.read g small hj
  have two := h.read g hi hj
  have three := h.read g small up
  have six := h.read g hi up
  rw [up_two] at two ⊢
  rw [up_three] at three
  rw [up_two,up_three,show 2*(3*place x a j)=6*place x a j by omega] at six
  exact (square g base two three six).2.1

theorem Sheet.five (h : Sheet u v x I J) (g : Row u v) (width : 0<I)
    (hi : i ≤ I) (hj : j ≤ J) (inside : i<I ∨ j<J) :
    Segment u v (place x i j) (place x i j+2734) 5 :=
  (h.read g hi hj).shape.five (h.ordinary g width hi hj inside) (h.read g hi hj).label

/-- The same centre residue at the base determines the phase at
every vertex, including the potentially sparse top corner. -/
theorem Sheet.phase (h : Sheet u v x I J) (g : Row u v) (width : 0<I)
    (hi : i ≤ I) (hj : j ≤ J) :
    angle u v (place x i j) = (2^i*3^j*angle u v x)%5 := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    induction j with
    | zero =>
      simp only [place,Nat.pow_zero,Nat.one_mul]
      exact (Nat.mod_eq_of_lt (by unfold angle centre;split <;> omega)).symm
    | succ j ih =>
      have prior := h.read g (Nat.zero_le _) (show j ≤ J by omega)
      have later := h.read g (Nat.zero_le _) hj
      have regular := h.ordinary g width (Nat.zero_le _) hj (.inl width)
      rw [up_three] at later regular ⊢
      have eq : angle u v (3*place x 0 j) = (3*angle u v (place x 0 j))%5 :=
        ((prior.triple later g).1 regular).2
      rw [eq,ih (by omega),Nat.mul_mod_mod,Nat.pow_succ',Nat.mul_assoc]
  | succ i ih =>
    rw [(h.horizontal g hi hj).2,ih (by omega),Nat.mul_mod_mod,Nat.pow_succ',
      Nat.mul_assoc 2 (2^i) (3^j),Nat.mul_assoc 2 (2^i*3^j)]

theorem Sheet.perfect (h : Sheet u v x k k) (g : Row u v) : Perfect u v x k := by
  intro i j hi hj
  exact (h.read g (Nat.le_of_lt hi) (Nat.le_of_lt hj)).ten
    (h.horizontal g hi (Nat.le_of_lt hj)).1 g

theorem Sheet.weight (h : Sheet u v x (k+6) (k+6)) (g : Row u v) (hx : 0<x) :
    ∃ n, 2^k ≤ OffsetGrid.weight u v n :=
  (h.perfect g).weight g hx

def Sheets (u v : Nat) := ∀ k, ∃ x, 0 < x ∧ Sheet u v x k k

theorem sheets_iff (g : Row u v) :
    Sheets u v ↔ OffsetGrid.Unbounded u v := by
  constructor
  · intro h
    apply (squares_iff g).mp
    intro k
    obtain ⟨x,hx,s⟩ := h k
    exact ⟨x,hx,s.perfect g⟩
  intro h k
  obtain ⟨x,hx,grid⟩ := ordinary_square g h k 2734 0
  refine ⟨x,hx,fun i j hi hj n lower upper => ?_⟩
  have all := grid i j (by omega) (by omega)
  have a := all (n-place x i j) (by omega)
  have b := all (n+30-place x i j) (by omega)
  rw [show place x i j+(n-place x i j)=n by omega] at a
  rw [show place x i j+(n+30-place x i j)=n+30 by omega,
    show (n+30-place x i j)%5=(n-place x i j)%5 by omega] at b
  exact a.trans b.symm

theorem Sheets.no_bound (h : Sheets u v) (g : Row u v) : ¬∃ c, PaperBound u v c := by
  apply (GrowthSquare.consequences g _).1
  exact (squares_iff g).mpr ((sheets_iff g).mp h)

end IMark.Long.ThirtyStep
