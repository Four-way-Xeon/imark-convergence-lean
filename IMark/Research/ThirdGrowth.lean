import IMark.Research.ThirdOrbit

/-!
# Growing a winning progression by two terms

Write w = u+v. Outside the multiples of three, only division by two
can block the propagation of a zero. Start with 2H winning terms
x+k w, with x even. The 2H+1 odd heaps 2x-w+2k w then have a
nondecreasing indicator of losing play. Indeed each intervening even
heap has one of the original winning terms as its exact half.

Read the middle term. If winning, the first H+1 are winning. If
losing, the last H+1 are losing, and adding the even subtraction
makes them winning. In either case the even heap one step w before
each selected odd heap is also winning. This gives 2H+2 terms.
-/

namespace IMark.Long.ThirdOrbit

open Tracks

variable {u v x y H i j : Nat}

/-- The starting heap is even and safely beyond the two initial steps. -/
structure Gap (u v x H : Nat) : Prop where
  large : 2*(u+v) ≤ x
  even : x%2 = 0
  safe : ¬ 3 ∣ x
  wins : ∀ k, k < 2*H → value u v (x+k*(u+v)) ≠ 0

private theorem on_odd (g : Game u v) (off : ¬ 3 ∣ y) (odd : y%2 = 1)
    (hit : value u v x = 0) (eq : x+(u+v) = y) : value u v y = 0 := by
  rw [← eq] at off odd ⊢
  apply (real_step g.pos g.lt hit).2.2.mpr
  intro bad
  have := gate_dvd bad
  omega

/-- Winning odd terms include the preceding even terms for free. -/
private theorem combine (g : Game u v) (large : 3*(u+v) ≤ y) (odd : y%2 = 1)
    (safe : ¬ 3 ∣ y) (win : ∀ k, k < H → value u v (y+2*k*(u+v)) ≠ 0) :
    Gap u v (y-(u+v)) H := by
  have sum := Nat.dvd_add g.du g.dv
  have par := g.odd
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k hk z
  apply win (k/2) (by omega)
  by_cases e : 2*(k/2) = k
  · rw [e]
    apply on_odd g (g.avoid safe k) _ z (by omega)
    rw [← e,Nat.mul_assoc]
    omega
  have eq : k = 2*(k/2)+1 := by omega
  rw [eq,Nat.succ_mul] at z
  rwa [show y-(u+v)+(2*(k/2)*(u+v)+(u+v)) = y+2*(k/2)*(u+v) by omega] at z

/-- The only possible division blocker between successive odd terms
would be an original entry of the winning progression. -/
theorem Gap.advance (h : Gap u v x H) (g : Game u v) (hy : y+(u+v) = 2*x)
    (hi : i < 2*H) (hit : value u v (y+2*i*(u+v)) = 0) :
    value u v (y+2*(i+1)*(u+v)) = 0 := by
  have eq : y+2*i*(u+v)+(u+v) = 2*(x+i*(u+v)) := by
    rw [Nat.mul_assoc,Nat.mul_add 2 x]
    omega
  have sum := Nat.dvd_add g.du g.dv
  have odd := g.odd
  have safe := h.safe
  have low := g.avoid safe i
  have mid : value u v (2*(x+i*(u+v))) = 0 := by
    rw [← eq]
    apply (real_step g.pos g.lt hit).2.2.mpr
    rw [eq]
    intro bad
    rcases gate_cases bad with ⟨_,z⟩|⟨_,_⟩
    · exact h.wins i hi (by simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using z)
    omega
  apply on_odd g (g.avoid (by omega : ¬ 3 ∣ y) _) _ mid
  · rw [Nat.mul_add 2 i, Nat.mul_one,Nat.add_mul,Nat.mul_assoc 2 i]
    rw [Nat.mul_add 2 x]
    omega
  rw [Nat.mul_assoc]
  omega

private theorem even_move (g : Game u v) :
    ∃ d, d ≤ u+v ∧ d%2 = 0 ∧ 3 ∣ d ∧
      ∀ n, value u v n = 0 → value u v (n+d) ≠ 0 := by
  have odd := g.odd
  by_cases e : u%2 = 0
  · exact ⟨u,by omega,e,g.du,fun _ => add_u_ne g.pos⟩
  exact ⟨v,by omega,by omega,g.dv,fun _ => add_v_ne (Nat.lt_trans g.pos g.lt)⟩

/-- The new start does not move backwards. Its upper bound allows
one to track the location of the progression throughout the proof. -/
theorem Gap.grow (h : Gap u v x H) (g : Game u v) :
    ∃ z, x ≤ z ∧ z ≤ 2*x+2*H*(u+v) ∧ Gap u v z (H+1) := by
  let y := 2*x-(u+v)
  have big := h.large
  have eq : y+(u+v) = 2*x := by unfold y; omega
  have large : 3*(u+v) ≤ y := by omega
  have odd : y%2 = 1 := by have := g.odd; omega
  have safe : ¬ 3 ∣ y := by have := h.safe; have := Nat.dvd_add g.du g.dv; omega
  by_cases middle : value u v (y+2*H*(u+v)) = 0
  · have tail (i : Nat) (le : i ≤ H) : value u v (y+2*(H+i)*(u+v)) = 0 := by
      induction i with
      | zero => exact middle
      | succ i ih =>
        rw [Nat.add_succ]
        exact h.advance g eq (by omega) (ih (by omega))
    obtain ⟨d,hd,even,div,move⟩ := even_move g
    let z := y+2*H*(u+v)+d
    have lo : 3*(u+v) ≤ z := by unfold z; omega
    have par : z%2 = 1 := by unfold z; rw [Nat.mul_assoc]; omega
    have off : ¬ 3 ∣ z := by have := g.avoid safe (2*H); unfold z; omega
    refine ⟨z-(u+v),by unfold z; omega,by unfold z; omega,combine g lo par off ?_⟩
    intro i hi
    have nz := move _ (tail i (by omega))
    rw [Nat.mul_add 2 H i,Nat.add_mul (2*H) (2*i)] at nz
    rwa [show z+2*i*(u+v) = y+(2*H*(u+v)+2*i*(u+v))+d by unfold z; omega]
  · refine ⟨y-(u+v),by omega,by omega,combine g large odd safe ?_⟩
    intro i hi hit
    have next (j : Nat) (le : i+j ≤ H) : value u v (y+2*(i+j)*(u+v)) = 0 := by
      induction j with
      | zero => exact hit
      | succ j ih =>
        rw [Nat.add_succ]
        exact h.advance g eq (by omega) (ih (by omega))
    apply middle
    simpa only [Nat.add_sub_of_le (by omega : i ≤ H)] using next (H-i) (by omega)

/-- An explicit exponential upper bound for the starting point, valid
for every requested late threshold N and every gap parameter H. -/
theorem long_gaps (g : Game u v) (N H : Nat) :
    ∃ x, N ≤ x ∧ x+2*(H+1)*(u+v) ≤ (4*(u+v)+6*N+2)*2^H ∧ Gap u v x H := by
  induction H with
  | zero =>
    let x := 2*(u+v)+6*N+2
    have sum := Nat.dvd_add g.du g.dv
    refine ⟨x,by unfold x; omega,?_,by unfold x; omega,by unfold x; omega,
      by unfold x; omega,fun k hk => by omega⟩
    simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add]
    unfold x
    omega
  | succ H ih =>
    obtain ⟨x,lo,up,gap⟩ := ih
    obtain ⟨z,le,hi,new⟩ := gap.grow g
    refine ⟨z,by omega,?_,new⟩
    rw [Nat.pow_succ 2 H,← Nat.mul_assoc]
    rw [Nat.mul_add 2 H,Nat.add_mul,Nat.mul_one] at up
    rw [Nat.mul_add 2 (H+1),Nat.add_mul,Nat.mul_one,Nat.mul_add 2 H,Nat.add_mul,Nat.mul_one]
    omega

/-- Arbitrarily long runs, with all divisions by three excluded. -/
theorem many (g : Game u v) (H : Nat) :
    ∃ x : Nat, ¬ 3 ∣ x ∧ ∀ k, k < H → value u v (x+k*(u+v)) ≠ 0 := by
  obtain ⟨x,_,_,h⟩ := long_gaps g 0 H
  exact ⟨x,h.safe,fun k hk => h.wins k (by omega)⟩

end IMark.Long.ThirdOrbit
