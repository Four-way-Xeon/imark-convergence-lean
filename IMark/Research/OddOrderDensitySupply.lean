import IMark.Research.OddOrderDensityTiles

/-!
# Covering arbitrarily many positive orders at once

The fresh squares contain orders one and two. Multiplying the older
list by nine shifts the orders by two and preserves the classification.
The exact integer recurrence supplies arbitrarily close lower bounds.
-/

namespace IMark.Long.OddOrder.Density
open ParameterTiles

def size (s : Kind) := size1 s*81 + size2 s

def weight (s : Kind) : Nat → Nat
  | 0 => 0
  | j+1 => size s*81^j + weight s j

theorem weight_formula (s : Kind) (j : Nat) : 80*weight s j+size s = size s*81^j := by
  induction j with
  | zero => simp [weight]
  | succ j ih => rw [weight,Nat.pow_succ,← Nat.mul_assoc];omega

private theorem square (j k : Nat) :
    81^j*(k*(k-1)) ≤ (9^j*k)*(9^j*k-1) := by
  have eq : 81^j*(k*(k-1)) = (9^j*k)*(9^j*(k-1)) := by
    rw [show (81:Nat)=9*9 by rfl,Nat.mul_pow]
    ac_rfl
  rw [eq]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_sub,Nat.mul_one]
  have := Nat.pow_pos (n := j) (by decide : 0 < 9)
  omega

private theorem fresh (s : Kind) (n : Nat) :
    ∃ ps : Pairs, ps.Nodup ∧ size s*(n*(n-1)) ≤ 2*ps.length ∧
      ∀ p ∈ ps, 0<p.1 ∧ p.1<p.2 ∧ p.2≤324*n ∧
        Assigned s p.1 p.2 ∧ ¬(27 ∣ p.1 ∧ 27 ∣ p.2) := by
  refine ⟨(layer1 s).triangle (9*n) ++ (layer2 s).triangle n,
    List.nodup_append.mpr ⟨(layer1 s).triangle_distinct _,(layer2 s).triangle_distinct _,?_⟩,?_,?_⟩
  · intro p hp q hq eq
    subst q
    obtain ⟨_,_,_,_,miss⟩ := (layer1 s).triangle_valid _ hp
    obtain ⟨_,_,_,_,a,b,_⟩ := (layer2 s).triangle_valid _ hq
    exact miss ⟨a,b⟩
  · have lo : 81*(n*(n-1)) ≤ (9*n)*(9*n-1) := square 1 n
    rw [List.length_append,Nat.mul_add,(layer1 s).triangle_length,(layer2 s).triangle_length,
      size,Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ lo) _
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨a,b,c,d,e⟩ := (layer1 s).triangle_valid _ h
    exact ⟨a,b,by omega,d,by omega⟩
  obtain ⟨a,b,c,d,_,_,e⟩ := (layer2 s).triangle_valid _ h
  exact ⟨a,b,c,d,e⟩

private def timesNine (p : Nat × Nat) : Nat × Nat := (9*p.1,9*p.2)

/-- Explicit witnesses for each of the three disjoint portions of the parameter space. -/
theorem supply (s : Kind) (j k : Nat) :
    ∃ ps : Pairs, ps.Nodup ∧ weight s j*(k*(k-1)) ≤ 2*ps.length ∧
      ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (36*9^j)*k ∧ Assigned s p.1 p.2 := by
  induction j with
  | zero => exact ⟨[],by simp,by simp [weight],by simp⟩
  | succ j ih =>
    obtain ⟨ps,nd,sz,valid⟩ := ih
    let n := 9^j*k
    have width : 36*9^(j+1)*k = 324*n := by
      unfold n
      rw [Nat.pow_succ,show (324:Nat)=36*9 by rfl]
      ac_rfl
    obtain ⟨qs,distinct,large,all⟩ := fresh s n
    refine ⟨qs ++ ps.map timesNine,List.nodup_append.mpr ⟨distinct,?_,?_⟩,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ nd
      intro p q ne eq
      have l := congrArg Prod.fst eq
      have r := congrArg Prod.snd eq
      simp only [timesNine] at l r
      exact ne (Prod.ext (by omega) (by omega))
    · intro p hp q hq eq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      subst p
      obtain ⟨_,_,_,_,miss⟩ := all _ hp
      have ⟨a,b⟩ := common (valid _ ht).2.2.2
      exact miss (by simp only [timesNine];omega)
    · have lo := Nat.mul_le_mul_left (size s) (square j k)
      rw [List.length_append,List.length_map,weight,Nat.add_mul,Nat.mul_assoc (size s),Nat.mul_add]
      exact Nat.add_le_add (Nat.le_trans lo large) sz
    intro p hp
    rw [width]
    rcases List.mem_append.mp hp with l | r
    · obtain ⟨a,b,c,d,_⟩ := all _ l
      exact ⟨a,b,c,d⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp r
    obtain ⟨a,b,c,d⟩ := valid _ hq
    rw [Nat.mul_assoc] at c
    simp only [timesNine]
    exact ⟨by omega,by omega,by unfold n;omega,nine d⟩

end IMark.Long.OddOrder.Density
