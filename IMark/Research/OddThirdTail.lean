import IMark.Research.Tracks

/-!
# Eventual parity on the two residue classes off the multiples of three

Both steps are odd multiples of three, congruent modulo four, and
the larger step is at least three times the smaller. Every even
losing heap not divisible by three lies below the smaller step
and is divisible by four. The odd heaps beyond u+v outside multiples
of three are therefore all losing.
-/

namespace IMark.Long.ThirdTail

open Tracks

variable {u v n : Nat}

structure Cone (u v : Nat) : Prop where
  pos : 0 < u
  ratio : 3*u ≤ v
  odd : u%2 = 1
  same : v%4 = u%4
  left : 3 ∣ u
  right : 3 ∣ v

theorem Cone.lt (g : Cone u v) : u < v := by
  have := g.pos
  have := g.ratio
  omega

private theorem cause (hn : ¬2 ∣ n) (unit : ¬3 ∣ n) (h : value u v n ≠ 0) :
    (u ≤ n ∧ value u v (n-u) = 0) ∨ (v ≤ n ∧ value u v (n-v) = 0) := by
  rw [value_eq] at h
  have zero : 0 ∈ (moves u v n).map (value u v) :=
    mem_of_lt_mex (Nat.pos_of_ne_zero h)
  obtain ⟨q,hq,z⟩ := List.mem_map.mp zero
  have div : q ∉ divisions [2,3] n := by
    intro e
    obtain ⟨d,hd,_,_,dv,_⟩ := mem_divisions.mp e
    simp at hd
    rcases hd with rfl|rfl <;> omega
  unfold moves IMark.moves at hq
  split at hq <;> split at hq <;> simp only [List.mem_cons] at hq <;> grind

theorem even (g : Cone u v) (unit : ¬3 ∣ n) (e : 2 ∣ n) (z : value u v n = 0) :
    n < u ∧ 4 ∣ n := by
  obtain ⟨hu,hv,odd,same,du,dv⟩ := g
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have half : value u v (n/2) ≠ 0 :=
      quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(n/2) = n by omega])
    by_cases small : n < u
    · refine ⟨small,?_⟩
      by_cases four : 4 ∣ n
      · exact four
      have := cause (by omega) (by omega) half
      omega
    have prev := sub_u_ne hu (by omega) z
    rcases cause (by omega) (by omega) prev with ⟨a,p⟩|⟨a,p⟩
    · obtain ⟨size,four⟩ := ih _ (by omega) (by omega) (by omega) p
      have sub : value u v (n/2-u) ≠ 0 :=
        quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(n/2-u) = n-u-u by omega])
      have := cause (by omega) (by omega) half
      omega
    obtain ⟨size,four⟩ := ih _ (by omega) (by omega) (by omega) p
    rcases cause (by omega) (by omega) half with ⟨_,q⟩|⟨_,_⟩
    · have := (ih _ (by omega) (by omega) (by omega) q).1
      omega
    omega

theorem parity (g : Cone u v) (large : u+v ≤ n) (unit : ¬3 ∣ n) :
    value u v n = 0 ↔ ¬2 ∣ n := by
  have lt := g.lt
  have odd := g.odd
  have same := g.same
  have du := g.left
  have dv := g.right
  constructor
  · intro z e
    have := even g unit e z
    omega
  intro o
  apply (real_zero_iff g.pos lt (by omega)).mpr
  refine ⟨fun z => ?_,fun z => ?_,fun gate => by have := gate_dvd gate; omega⟩
  · have := even g (by omega) (by omega) z
    omega
  have := even g (by omega) (by omega) z
  omega

end IMark.Long.ThirdTail
