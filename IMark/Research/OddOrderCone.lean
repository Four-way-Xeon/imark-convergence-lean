import IMark.Research.OddOrderNine

/-!
# All odd exponents have the same outcome sequence in the cone

For y ≥ 3x, multiplying both subtraction steps by a positive odd
power A of three and reading the A-multiples gives the same zero
positions as A=3, starting at heap zero. The full pointwise
classification therefore reduces to the case A=3 when 9 ∤ x+y.
-/

namespace IMark.Long.OddOrder
variable {A x y j n : Nat}

namespace Cone

theorem base (g : Pair A x y j) : Pair 3 x y 0 :=
  ⟨rfl,by decide,g.pos,g.lt,g.odd,g.equal,g.unit,g.opposite⟩

theorem shape (g : Pair A x y j) (ratio : 3*x≤y) : ThirdTail.Cone (3*x) (3*y) := by
  have p := (base g).same
  exact ⟨p.pos,by omega,p.odd,p.equal,p.left,p.right⟩

theorem project (g : Pair A x y j) (ratio : 3*x≤y) (n : Nat) :
    Z A x y n ↔ Z 3 x y n := by
  obtain ⟨k,e⟩ := g.even
  have p : A=9^k*3 := by rw [g.power,Nat.pow_succ,e,Nat.pow_mul]
  unfold Z
  rw [p,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  exact (Nine.powers (shape g ratio) k).1 (3*n)

theorem resets (g : Pair A x y j) (ratio : 3*x≤y) (n : Nat) :
    Reset A x y n ↔ Reset 3 x y n := by
  unfold Reset Jump
  rw [project g ratio,project g ratio,project g ratio]

theorem recurring (g : Pair A x y j) (ratio : 3*x≤y) :
    Recurring A x y ↔ Recurring 3 x y := by
  simp only [Recurring,resets g ratio]

theorem pointwise (g : Pair A x y j) (ratio : 3*x≤y) (nine : ¬9 ∣ x+y) :
    Rank.Pointwise (A*x) (A*y) ↔ Rank.Pointwise (3*x) (3*y) := by
  rw [g.pointwise_iff nine,(base g).pointwise_iff nine,recurring g ratio]

end Cone

theorem cone_projection {k : Nat} (odd : ¬2 ∣ k) (lt : x<y) (ox : x%2=1)
    (eq : y%4=x%4) (ux : ¬3 ∣ x) (sum : 3 ∣ x+y) (ratio : 3*x≤y) :
    (∀ n, Z (3^k) x y n ↔ Z 3 x y n) ∧
    (∀ n, Reset (3^k) x y n ↔ Reset 3 x y n) ∧
    (¬9 ∣ x+y → (Rank.Pointwise (3^k*x) (3^k*y) ↔ Rank.Pointwise (3*x) (3*y))) := by
  cases k with
  | zero => omega
  | succ j =>
    have g : Pair (3^(j+1)) x y j := ⟨rfl,by omega,by omega,lt,ox,eq,ux,sum⟩
    exact ⟨Cone.project g ratio,Cone.resets g ratio,Cone.pointwise g ratio⟩

end IMark.Long.OddOrder
