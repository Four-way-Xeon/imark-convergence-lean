import IMark.Research.ParameterTiles
import IMark.Research.ObstructionTiles
import IMark.Research.CongruenceGrid

/-!
# Positive lower proportions on both sides of uniform convergence

The divisor set is fixed at {2,3}. The ambient sample space consists
of all integer pairs 0 < u < v < N. Bounds refer to one uniform delay
per pair, without a common delay across different games.
-/

namespace IMark.Long.ParameterTiles

open ObstructionTiles

def Fails (u v : Nat) := ∀ c, ¬ PaperBound u v c

def Uniform (u v : Nat) := ∃ c, PaperBound u v c

private def liftCode (i j t : Nat) : Nat × Nat :=
  (144*i+(t/144+1),144*j+(t%144+1))

private theorem lift_unique {i j a b : Nat} (eq : liftCode i j a = liftCode i j b) : a = b := by
  have e := congrArg Prod.fst eq
  have e' := congrArg Prod.snd eq
  simp only [liftCode] at e e'
  omega

def tiles : Tile Fails 144 8496 where
  block := fun i j => codes.map (liftCode i j)
  «length» := by intro i j; rw [List.length_map,code_count]
  distinct := by
    intro i j
    have h : codes.Nodup := List.nodup_range.filter _
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (lift_unique e)) h)
  valid := by
    intro i j lt p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨range,yes⟩ := List.mem_filter.mp ht
    have sz := List.mem_range.mp range
    simp only [liftCode]
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact sound (x := t/144+1) (y := t%144+1)
      (by omega) (by omega) (by omega) (by omega) yes

theorem negative_count (N : Nat) :
    let k := (N-1)/144
    ∃ ps : Pairs, ps.Nodup ∧ ps.length = 4248*(k*(k-1)) ∧
      ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧ Fails p.1 p.2 := by
  intro k
  have lim : 144*k ≤ N-1 := Nat.mul_div_le _ _
  have len := tiles.triangle_length k
  refine ⟨tiles.triangle k,tiles.triangle_distinct k,by omega,?_⟩
  intro p hp
  obtain ⟨a,b,c,d⟩ := tiles.triangle_valid p hp
  exact ⟨a,b,by omega,d⟩

/-- Every rational number below 59/144 eventually underestimates the
fraction of pairs for which there is no uniform bound. -/
theorem negative : Lower Fails 59 144 :=
  tiles.lower (by decide) (by intro r s h;omega)

/-- Here every positive example can use 5160uv(v-u) as a bound. -/
theorem polynomial : Lower
    (fun u v => PaperBound u v (516*ThirdResidues.cutoff u v)) 11 5832 := by
  apply lower_of_count (a := 11) (b := 5832) (m := 1296) (size := 3168) (by decide) (by
    intro r s h
    have h' := Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 288)
    rw [Nat.mul_assoc,Nat.mul_assoc s] at h'
    exact h')
  intro k
  obtain ⟨ps,nodup,size,valid⟩ := Planes.Triple.Grid.many (1296*k)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 1296)] at size
  have small := Nat.mul_le_mul_left k (Nat.sub_le k 1)
  refine ⟨ps,nodup,by omega,?_⟩
  intro p hp
  obtain ⟨a,b,c,d⟩ := valid p hp
  exact ⟨a,b,by omega,d⟩

/-- A smaller positive proportion holds even for a linear bound. -/
theorem linear : Lower (fun u v => PaperBound u v (688*v)) 11 34992 := by
  apply lower_of_count (a := 11) (b := 34992) (m := 1296) (size := 528) (by decide) (by
    intro r s h
    have h' := Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 48)
    rw [Nat.mul_assoc,Nat.mul_assoc s] at h'
    exact h')
  intro k
  obtain ⟨ps,nodup,size,valid⟩ := Planes.Triple.many (1296*k)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 1296)] at size
  refine ⟨ps,nodup,by omega,?_⟩
  intro p hp
  obtain ⟨a,b,c,d⟩ := valid p hp
  exact ⟨a,b,by omega,d⟩

theorem positive : Lower Uniform 11 5832 := by
  intro r s lt
  obtain ⟨M,h⟩ := polynomial r s lt
  refine ⟨M,?_⟩
  intro N large
  obtain ⟨ps,nodup,size,valid⟩ := h N large
  refine ⟨ps,nodup,size,?_⟩
  intro p hp
  obtain ⟨a,b,c,d⟩ := valid p hp
  exact ⟨a,b,c,_,d⟩

theorem coexistence : Lower Uniform 11 5832 ∧ Lower Fails 59 144 :=
  ⟨positive,negative⟩

end IMark.Long.ParameterTiles
