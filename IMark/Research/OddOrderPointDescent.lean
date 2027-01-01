import IMark.Research.OddOrderPointOne

/-!
# Four backwards moves

A predicted one on an even cell must have a predicted one two
subtractions earlier, by passing through an odd unit cell. In four
moves from a cell congruent to six modulo twelve, both endpoints
are multiples of three. The two subtraction sizes therefore occur
exactly twice each.
-/

namespace IMark.Long.OddOrder
variable {A x y j a n p s : Nat} {f : Nat → Nat}

def threshold (A x y j a : Nat) := a+A*y+cutoff A x y j

namespace Pair

theorem late (g : Pair A x y j) (l : threshold A x y j a ≤ n) : Late A x y j a n := by
  have := Nat.le_mul_of_pos_left n g.size
  unfold threshold at l
  exact ⟨by omega,by omega⟩

private theorem back (g : Pair A x y j) (hf : Follows (A*x) (A*y) a f)
    (l : threshold A x y j a+2*y ≤ n) (even : 2 ∣ n) (hit : f (A*n) = 1) :
    ∃ q, (n=q+2*x ∨ n=q+(x+y) ∨ n=q+2*y) ∧ f (A*q) = 1 := by
  have := g.facts
  have pick : ∃ p, (p=x ∨ p=y) ∧ ¬3 ∣ n-p := by
    by_cases d : 3 ∣ n-x
    · exact ⟨y,.inr rfl,by omega⟩
    exact ⟨x,.inl rfl,d⟩
  obtain ⟨p,e,unit⟩ := pick
  have stop : f (A*(n-p)) ≠ 1 := by
    have size : a+A*y ≤ A*n := (g.late (a := a) (n := n) (by omega)).2
    have ne := mex_not_mem (f (A*n-A*y) :: f (A*n-A*x) :: divValues (A*x) (A*y) (A*n))
    rw [← hf _ size,hit] at ne
    intro eq
    apply ne
    rw [← eq,Nat.mul_sub_left_distrib A n p]
    rcases e with rfl|rfl <;> simp
  by_cases d : f (A*(n-p-x))=1
  · exact ⟨_,by omega,d⟩
  have v : f (A*(n-p-y))=1 := Classical.byContradiction fun miss =>
    stop (g.odd_unit hf (g.late (by omega)) (by omega) unit d miss)
  exact ⟨_,by omega,v⟩

theorem central (g : Pair A x y j) (hf : Follows (A*x) (A*y) a f)
    (l : threshold A x y j a+4*y ≤ n) (row : n%12=6) (hit : f (A*n)=1) :
    f (A*(n-2*(x+y)))=1 := by
  have := g.facts
  obtain ⟨q,first,one⟩ := g.back hf (by omega) (by omega) hit
  obtain ⟨r,next,two⟩ := g.back hf (by omega) (by omega) one
  have e : r%4=2 := by omega
  have d := g.no_even_unit hf (g.late (by omega)) e two
  have eq : n=r+2*(x+y) := by
    have tri : x%3=1 ∧ y%3=2 ∨ x%3=2 ∧ y%3=1 := by omega
    rcases tri with ⟨a,b⟩|⟨a,b⟩ <;> omega
  rwa [eq,Nat.add_sub_cancel]

private theorem locate (g : Pair A x y j) (hf : Follows (A*x) (A*y) a f)
    (l : threshold A x y j a+2*y ≤ n) (even : 2 ∣ n) (hit : f (A*n) = 1) :
    ∃ r, n ≤ r+2*y ∧ r%12=6 ∧ f (A*r) = 1 := by
  have := g.facts
  by_cases z : n%4=2
  · have d := g.no_even_unit hf (g.late (by omega)) z hit
    exact ⟨n,by omega,by omega,hit⟩
  obtain ⟨r,d,q⟩ := g.back hf l even hit
  have div := g.no_even_unit hf (g.late (by omega)) (by omega) q
  exact ⟨r,by omega,by omega,q⟩

/-- For each start all sufficiently late even cells have predicted
value different from one. The conclusion is uniform over initial
values, but the threshold need not be uniform over starts. -/
theorem even_not_one (g : Pair A x y j) (stop : EvenStop A x y (ThirdLayers.start (A*x) (A*y) (j+1)))
    (outcome : ∀ f, Follows (A*x) (A*y) a f → ∀ n, s ≤ n → Z A x y n → f (A*n)=0) :
    ∃ t, ∀ f, Follows (A*x) (A*y) a f → ∀ n, t ≤ n → 2 ∣ n → f (A*n)≠1 := by
  let P := fun n => ∀ f, Follows (A*x) (A*y) a f → f (A*n)≠1
  let L := s+threshold A x y j a+4*y
  have := g.facts
  have reach (n : Nat) (l : L≤n) (row : n%12=6) : ∃ i, P (n+i*(2*(x+y))) := by
    have big : ThirdLayers.start (A*x) (A*y) (j+1)+2*y ≤ n := by
      unfold L threshold cutoff at l
      omega
    obtain ⟨i,z⟩ := stop n big row
    refine ⟨i,?_⟩
    intro f hf
    unfold L at l
    dsimp only at z
    rcases z with z|⟨z₁,z₂,z₃⟩
    · rw [outcome f hf _ (by omega) z]
      decide
    intro bad
    have e : 2 ∣ n+i*(2*(x+y)) := by rw [Nat.mul_left_comm i 2];omega
    obtain ⟨r,choices,one⟩ := g.back hf (by omega) e bad
    have hit : Z A x y r := by
      rcases choices with u|u|u
      · rwa [u,Nat.add_sub_cancel] at z₁
      · rwa [u,Nat.add_sub_cancel] at z₂
      rwa [u,Nat.add_sub_cancel] at z₃
    have eq := outcome f hf r (by omega) hit
    omega
  have step (n : Nat) (l : L≤n) (row : n%12=6) (p : P n) : P (n+2*(x+y)) := by
    intro f hf one
    have q := g.central hf (by unfold L at l;omega) (by omega) one
    rw [Nat.add_sub_cancel] at q
    exact p f hf q
  obtain ⟨t,h⟩ := eventually (P:=P) (m:=2*(x+y)) (d:=12)
    (by omega) (by omega) reach step
  refine ⟨t+L+2*y,?_⟩
  intro f hf n l e hit
  obtain ⟨r,d,row,one⟩ := g.locate hf (by unfold L at l;omega) e hit
  exact h r (by omega) row f hf one

end Pair
end IMark.Long.OddOrder
