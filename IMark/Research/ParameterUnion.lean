import IMark.Research.EvenAlignedTotal
import IMark.Research.OddOrderDensityRatio

/-!
# Adding disjoint families of the two outcomes

The equal positive orders give a new positive family disjoint from
the polynomial grid. On the negative side they overlap older tests,
so retain only odd pairs equal modulo four on the new layers.
-/

namespace IMark.Long.ParameterTiles.Union

open EvenAligned OddOrder.Density Planes.Triple

variable {u v : Nat}

private theorem scale {r s a b : Nat} (k : Nat) (pos : 0<k)
    (h : r*b<s*a) : r*(b*k)<s*(a*k) := by
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h pos

private theorem uneven {x y : Nat} (h : Side x y) {k : Nat} (hk : 0<k)
    (a : ThirdLayers.Exact k x) (b : ThirdLayers.Exact k y) : False := by
  by_cases small : k=1
  · subst k
    exact b.2 h.facts.2.1
  have d : 9 ∣ 3^k := Nat.pow_dvd_pow 3 (by omega : 2≤k)
  exact h.2.2.1 (Nat.dvd_trans d a.1)

theorem outside_same (h : Pair u v) : ¬Same u v := by
  rintro ⟨k,hk,a,b⟩
  rcases h with h|h
  · exact uneven h hk a b
  exact uneven h hk b a

theorem different_orders : Lower (fun u v => ¬Same u v ∧ Uniform u v) 11 5832 := by
  apply lower_of_count (a:=11) (b:=5832) (m:=1296) (size:=3168) (by decide)
  · intro r s h
    rw [show 1296*1296=5832*288 by decide,show (3168:Nat)=11*288 by decide]
    exact scale 288 (by decide) h
  intro k
  refine ⟨Grid.witnesses k,Grid.unique k,?_,?_⟩
  · have small := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    rw [Grid.size]
    omega
  intro p hp
  obtain ⟨a,b,c,d⟩ := Grid.correct hp
  exact ⟨a,b,by omega,outside_same (Grid.side hp),_,d⟩

theorem uniform : Lower Uniform 163 29160 := by
  intro r s h
  exact add_lower (by decide) (by decide) different_orders OddOrder.Density.positive
    (fun _ _ p q => p.1 q.1) (fun _ _ p => p.2) (fun _ _ q => q.2) r s (scale 54 (by decide) h)

def Extra (u v : Nat) : Prop := Other u v ∧ 3 ∣ u ∧ 3 ∣ v ∧ u%4=v%4

theorem extra_witness (lt : u<v) (e : Assigned .alignedFail u v) : Extra u v := by
  have d := common e
  obtain ⟨k,x,y,pos,rfl,rfl,h⟩ := e
  obtain ⟨units,odd,four,bad⟩ := h
  have op : (3^k*x)%2=1 := by
    rw [Nat.mul_mod,ThirdLayers.pow_odd,odd]
  have eq : (3^k*x)%4=(3^k*y)%4 := by
    rw [Nat.mul_mod,Nat.mul_mod (3^k) y,four]
  refine ⟨⟨by omega,fun c b => ?_⟩,d.1,d.2,eq⟩
  exact bad ((OddOrder.classification pos (Nat.lt_of_mul_lt_mul_left lt) units.1 units.2).mp ⟨c,b⟩)

theorem extra : Lower Extra 7 2160 := by
  intro r t lt
  have gap : r*103680<t*size .alignedFail := scale 48 (by decide) lt
  obtain ⟨M,h⟩ := OddOrder.Density.lower .alignedFail r t gap
  refine ⟨M,?_⟩
  intro N hn
  obtain ⟨ps,nd,sz,valid⟩ := h N hn
  refine ⟨ps,nd,sz,?_⟩
  intro p hp
  obtain ⟨a,b,c,d⟩ := valid _ hp
  exact ⟨a,b,c,extra_witness b d⟩

theorem remaining : Lower Other 397 2160 := by
  intro r s h
  exact add_lower (by decide) (by decide) prior_density extra
    (fun _ _ p q => p.2 q.2) (fun _ _ p => p.1) (fun _ _ q => q.1) r s (scale 72 (by decide) h)

theorem fails : Lower Fails 917 2160 := by
  intro r s h
  exact add_others (by decide) remaining r s (scale 54 (by decide) h)

theorem proportions : Lower Uniform 163 29160 ∧ Lower Fails 917 2160 := ⟨uniform,fails⟩

end IMark.Long.ParameterTiles.Union
