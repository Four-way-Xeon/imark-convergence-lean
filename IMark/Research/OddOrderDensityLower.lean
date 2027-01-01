import IMark.Research.OddOrderDensitySupply

/-!
# Lower proportions for a partition into four parts

All fractions here use the denominator 270. The first two parts
are the two answers at equal positive orders. The other parts
have unequal positive orders or at least one step prime to three.
-/

namespace IMark.Long.OddOrder.Density
open ParameterTiles

private theorem enough (s : Kind) (r t : Nat) (lt : r*103680 < t*size s) :
    ∃ j, r*((36*9^j)*(36*9^j)) < t*weight s j := by
  let j := t*size s
  have large : t*size s < 81^j := by
    change j < 81^j
    clear_value j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  refine ⟨j,?_⟩
  have eq : (36*9^j)*(36*9^j) = 1296*81^j := by
    rw [show (1296:Nat)=36*36 by rfl,show (81:Nat)=9*9 by rfl,Nat.mul_pow]
    ac_rfl
  have gap := Nat.mul_le_mul_right (81^j) lt
  rw [Nat.succ_mul,Nat.mul_assoc r,Nat.mul_left_comm r 103680] at gap
  have wt := congrArg (t * ·) (weight_formula s j)
  rw [Nat.mul_add,Nat.mul_left_comm t 80,← Nat.mul_assoc t (size s)] at wt
  rw [eq,Nat.mul_left_comm r 1296]
  omega

theorem lower (s : Kind) : Lower (Assigned s) (size s) 103680 := by
  intro r t lt
  obtain ⟨j,goal⟩ := enough s r t lt
  exact lower_of_count (Nat.mul_pos (by decide : 0 < 36) (Nat.pow_pos (by decide : 0 < 9)))
    (a := weight s j) (b := (36*9^j)*(36*9^j)) (fun _ _ h => h) (supply s j) r t goal

def Outside (u v : Nat) := ¬(3 ∣ u ∧ 3 ∣ v)

private def lift (i j t : Nat) : Nat × Nat :=
  (3*i+(t/3+1),3*j+(t%3+1))

private def layer0 : Tile Outside 3 8 where
  block := fun i j => (List.range 8).map (lift i j)
  «length» := by intro i j;rw [List.length_map,List.length_range]
  distinct := by
    intro i j
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro a b ne eq
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    simp only [lift] at l r
    omega
  valid := by
    intro i j ij p hp
    obtain ⟨t,hit,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hit
    simp only [lift,Outside]
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    omega

theorem outside : Lower Outside 240 270 :=
  layer0.lower (by decide) (by intro r t lt;omega)

private theorem scale {r t a : Nat} (lt : r*270<t*a) : r*103680<t*(a*384) := by
  have h := Nat.mul_lt_mul_of_pos_right lt (by decide : 0<384)
  rw [Nat.mul_assoc r,Nat.mul_assoc t] at h
  exact h

theorem mixed : Lower (Assigned .mixed) 15 270 := by
  intro r t lt
  exact lower .mixed r t (scale lt)

theorem positive : Lower Pass 1 270 := by
  intro r t lt
  obtain ⟨M,h⟩ := lower .yes r t (scale lt)
  refine ⟨M,?_⟩
  intro N hn
  obtain ⟨ps,nd,sz,valid⟩ := h N hn
  refine ⟨ps,nd,sz,?_⟩
  intro p hp
  obtain ⟨a,b,c,d⟩ := valid _ hp
  exact ⟨a,b,c,assigned_yes b d⟩

theorem negative : Lower Fail 14 270 := by
  intro r t lt
  obtain ⟨M,h⟩ := lower .no r t (scale lt)
  refine ⟨M,?_⟩
  intro N hn
  obtain ⟨ps,nd,sz,valid⟩ := h N hn
  refine ⟨ps,nd,sz,?_⟩
  intro p hp
  obtain ⟨a,b,c,d⟩ := valid _ hp
  exact ⟨a,b,c,assigned_no b d⟩

end IMark.Long.OddOrder.Density
