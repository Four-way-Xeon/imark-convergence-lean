import Std

/-!
# Separating two exponent classes modulo any integer

For L = 5l, the intercept at 2^i * 3^j * L, after doubling, is
controlled by 2^i * (3^j * (2l-1) - 1). In each modulus 2m with
m at least two, one can keep this quantity away from the value
at one fixed ternary exponent, even on two full arithmetic
progressions of exponents. The proof needs no coprimality.
-/

namespace IMark.Long.OffsetGrid.WeightResidue

variable {l m i j r x y p : Nat}

theorem cancel (hp : 0 < p) (a x y : Nat) :
    (a+x)%p = (a+y)%p ↔ x%p = y%p := by
  have back (z : Nat) : ((a+z)%p+(p-a%p))%p = z%p := by
    rw [← Nat.mod_add_mod a p z,Nat.mod_add_mod,Nat.add_right_comm,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hp)),Nat.add_comm,Nat.add_mod_right]
  constructor
  · intro eq
    rw [← back x,← back y,eq]
  intro eq
  rw [Nat.add_mod,Nat.add_mod a y,eq]

private theorem collision (d : Nat) (hp : 0 < p) :
    ∃ i j, i < j ∧ d^i%p = d^j%p := by
  apply Classical.byContradiction
  intro bad
  let f i := d^i%p
  have nd : ((List.range (p+1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.getElem_map,List.getElem_range]
    exact fun e => bad ⟨i,j,ij,e⟩
  have sub : (List.range (p+1)).map f ⊆ List.range p := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (Nat.mod_lt _ hp)
  have too_many := nd.length_le_of_subset sub
  rw [List.length_map,List.length_range,List.length_range] at too_many
  omega

private theorem period (d : Nat) (hp : 0 < p) :
    ∃ s r, 0 < r ∧ ∀ j t, s ≤ j → d^(j+r*t)%p = d^j%p := by
  obtain ⟨s,b,lt,same⟩ := collision d hp
  let r := b-s
  have once (i : Nat) (hi : s ≤ i) : d^(i+r)%p = d^i%p := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show s+u+r=b+u by unfold r; omega,Nat.pow_add,Nat.pow_add,
      Nat.mul_mod,← same,← Nat.mul_mod]
  refine ⟨s,r,by unfold r; omega,?_⟩
  intro j t hj
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,once _ (by omega),ih]

def code (l j : Nat) := 3^j*(2*l-1)-1

theorem code_eq (hl : 0 < l) (j : Nat) : 3^j*(2*l) = 3^j+1+code l j := by
  have le := Nat.le_mul_of_pos_left (2*l-1) (Nat.pow_pos (n := j) (by decide : 0 < 3))
  have low := Nat.le_mul_of_pos_right (3^j) (show 0 < 2*l-1 by omega)
  rw [Nat.mul_sub,Nat.mul_one] at le low
  rw [code,Nat.mul_sub,Nat.mul_one]
  omega

private theorem common (hl : 0 < l) (hp : 0 < p) (e : 3^x%p = 3^y%p) :
    code l x%p = code l y%p := by
  have eq (j : Nat) : 1+code l j = 3^j*(2*l-1) := by
    have lo := Nat.mul_pos (Nat.pow_pos (n := j) (by decide : 0 < 3))
      (show 0 < 2*l-1 by omega)
    unfold code
    omega
  rw [← cancel hp 1,eq,eq,Nat.mul_mod,e,← Nat.mul_mod]

private theorem nonzero (hl : 0 < l) (hp : 2 < p) (s : Nat) :
    ∃ j, s ≤ j ∧ code l j%p ≠ 0 := by
  by_cases e : code l s%p = 0
  · have next : code l (s+1) = 3*code l s+2 := by
      have := code_eq hl s
      have more := code_eq hl (s+1)
      rw [Nat.pow_succ',Nat.mul_assoc] at more
      omega
    refine ⟨s+1,by omega,?_⟩
    rw [next,Nat.add_mod,Nat.mul_mod,e,Nat.mul_zero,Nat.zero_mod,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt hp]
    decide
  exact ⟨s,Nat.le_refl _,e⟩

private theorem different (hp : 0 < p) (nz : x%p ≠ 0) (s : Nat) :
    ∃ i, s ≤ i ∧ (2^i*x)%p ≠ x%p := by
  by_cases e : (2^s*x)%p = x%p
  · refine ⟨s+1,by omega,?_⟩
    intro same
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_mod, e,← Nat.mul_mod] at same
    have eq : (x+x)%p = (x+0)%p := by rw [← Nat.two_mul,Nat.add_zero]; exact same
    exact nz ((cancel hp _ _ _).mp eq)
  exact ⟨s,Nat.le_refl _,e⟩

structure Classes (l m i j r : Nat) : Prop where
  pos : 0 < r
  fixed : ∀ t, code l (j+r*t)%(2*m) = code l j%(2*m)
  apart : ∀ a b, (2^(i+r*a)*code l (j+r*b))%(2*m) ≠ code l j%(2*m)

theorem classes (hl : 0 < l) (hm : 1 < m) : ∃ i j r, Classes l m i j r := by
  have large : 2 < 2*m := by omega
  have pos : 0 < 2*m := by omega
  obtain ⟨a,u,hu,px⟩ := period 2 pos
  obtain ⟨b,v,hv,py⟩ := period 3 pos
  obtain ⟨j,hj,nz⟩ := nonzero hl large b
  obtain ⟨i,hi,ne⟩ := different pos nz a
  have same (t : Nat) : code l (j+u*v*t)%(2*m) = code l j%(2*m) := by
    rw [Nat.mul_comm u v,Nat.mul_assoc v u]
    exact common hl pos (py _ _ hj)
  refine ⟨i,j,u*v,Nat.mul_pos hu hv,same,?_⟩
  intro x y
  rw [Nat.mul_mod,same,Nat.mul_assoc u,px _ _ hi,← Nat.mul_mod]
  exact ne

end IMark.Long.OffsetGrid.WeightResidue
