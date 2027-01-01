import IMark.Research.OppositeClassification

/-!
# Two further propagation rules

An extra pair of exact divisions by three yields a second affine
multiplier, 162. On the lower odd layer, a zero on an even heap
survives multiplication by four. These statements do not assume
that the reduced steps are coprime.
-/

namespace IMark.Long.Opposite.Game

open Tracks ThirdLayers

variable {A x y k h n m : Nat}

private theorem descend (g : Game A x y k h) (late : cut A x y k ≤ m)
    (unit : 3 ∣ m) (op : 4 ∣ m+x) (no : ¬Z A x y m) : Z A x y (m/3) := by
  have := g.facts
  unfold cut at late
  have odd := g.odds (show ¬2 ∣ m by omega)
  have gate : 0 ∈ divValues (A*x) (A*y) (A*m) := by
    apply Classical.byContradiction
    intro clear
    exact no ((g.zero (by omega)).mpr
      ⟨g.no_two (by omega) (by omega) (by omega),g.no_two (by omega) (by omega) (by omega),
        clear⟩)
  rcases gate_cases gate with ⟨d,_⟩|⟨_,z⟩
  · contradiction
  unfold Z
  rwa [Nat.mul_div_assoc _ unit] at z

theorem affine162 (g : Game A x y k h) (late : cut A x y k ≤ n)
    (row : n%12 = 6) (hit : Z A x y (162*(n+x))) : Z A x y n := by
  have := g.facts
  have no : ¬Z A x y (81*(n+x)) :=
    g.avoid (by omega) (.inl rfl) (by rwa [show 2*(81*(n+x))=162*(n+x) by omega])
  have q := g.descend (by omega) (by omega) (by omega) no
  rw [show 81*(n+x)/3=3*(9*(n+x)) by omega] at q
  have q' := g.descend (by omega) (by omega) (by omega) (g.avoid (by omega) (.inr rfl) q)
  rw [show 9*(n+x)/3=3*(n+x) by omega] at q'
  have stop := g.avoid (by omega) (.inr rfl) q'
  unfold cut at late
  rcases g.cause (by omega) (by omega) (by omega) stop with l|r
  · simpa using l
  exact False.elim (g.no_two (by omega) (by omega) (by omega) r)

theorem spread162 (g : Game A x y k h) {r : Nat} (bad : Miss A x y k h r) :
    Miss A x y k h (162*(r+x)) := by
  obtain ⟨n,l,e,res,w⟩ := bad
  refine ⟨162*(n+x),by omega,by have := g.facts;omega,?_,
    fun z => w (g.affine162 l e z)⟩
  rw [Nat.mul_mod,Nat.mul_mod 162 (r+x),Nat.add_mod_eq_add_mod_right x res]

private theorem four (g : Game A x y k h) (large : startAt A x y k ≤ n)
    (unit : ¬3 ∣ n) (z : value (A*x) (A*y) (A*n/3) = 0) :
    value (A*x) (A*y) (A*(4*n)/3) = 0 := by
  have ⟨hu,hv,ou,ov,_,_⟩ := g.same
  have odd := g.odd
  let m := A*(4*n)/3
  have grade : Exact k m := by
    unfold m
    have eq : A*(4*n)/3 = 3^k*(4*n) := by
      rw [g.power,Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    rw [eq]
    exact exact_mul (by omega)
  have du : 3^(k+1) ∣ A*x := by rw [← g.power]; exact Nat.dvd_mul_right _ _
  have dv : 3^(k+1) ∣ A*y := by rw [← g.power]; exact Nat.dvd_mul_right _ _
  have d := Nat.dvd_mul_right_of_dvd g.third n
  have eq : m = 4*(A*n/3) := by unfold m;rw [Nat.mul_left_comm];omega
  have size := Nat.le_mul_of_pos_left n g.size
  have old := big (j := k) g.same
  unfold startAt at large
  rw [next] at large
  change value (A*x) (A*y) m = 0
  apply (real_zero_iff hu hv (by omega)).mpr
  refine ⟨(g.old _ (by omega) (grade.sub dv (by omega))).2 (.inr ⟨odd,by omega⟩),
    (g.old _ (by omega) (grade.sub du (by omega))).2 (.inr ⟨odd,by omega⟩),?_⟩
  intro gate
  rcases gate_cases gate with ⟨e,hz⟩|⟨e,hz⟩
  · exact quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(A*n/3)=m/2 by omega]) z
  cases k with
  | zero => omega
  | succ k =>
    have down := Nat.pow_dvd_pow 3 (show k+1 ≤ k+2 by omega)
    have prev := layers g.same (Nat.dvd_trans down du) (Nat.dvd_trans down dv)
    rw [next] at large
    exact (prev _ (by omega) grade.third.2).2 (.inl ⟨by omega,by omega⟩) hz

theorem forbidden (g : Game A x y k h) (large : startAt A x y k ≤ n)
    (unit : ¬3 ∣ n) (two : n%4 = 2) (i : Nat) : ¬Z A x y (4^i*n) := by
  have all (j : Nat) : value (A*x) (A*y) (A*(4^j*n)/3) = 0 ∧ ¬3 ∣ 4^j*n := by
    induction j with
    | zero => simpa using And.intro ((g.prior large unit).1 two) unit
    | succ j ih =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      have l := Nat.le_mul_of_pos_left n (show 0 < 4^j from Nat.pow_pos (by decide))
      exact ⟨g.four (by omega) ih.2 ih.1,by have := ih.2;omega⟩
  intro z
  have d := Nat.dvd_mul_right_of_dvd g.third (4^i*n)
  have size := Nat.mul_pos g.size (Nat.mul_pos (show 0 < 4^i from Nat.pow_pos (by decide))
    (show 0 < n by omega))
  exact quotient_ne (.inr rfl) (by omega)
    (by unfold Z at z; rwa [show 3*(A*(4^i*n)/3)=A*(4^i*n) by omega]) (all i).1

end IMark.Long.Opposite.Game
