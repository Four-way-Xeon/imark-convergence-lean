import IMark.Research.ThirdStops

/-!
# Decoupling the lower layers without a ratio restriction

If the two odd subtraction steps are multiples of A = 3^(k+1)
and agree modulo four, every sufficiently late discrepancy must
occur on a multiple of A. The bound is independent of the start.
-/

namespace IMark.Long.ThirdLayers

open Tracks ThirdResidues

variable {u v j n a k : Nat} {f : Nat → Nat}

private theorem guard (g : Same u v) (du : 3^(j+1) ∣ u) (dv : 3^(j+1) ∣ v)
    (e : Exact j n) (late : 3*start u v j ≤ n)
    (test : (2 ∣ j ∧ n%4 = 2) ∨ (¬2 ∣ j ∧ ¬2 ∣ n)) :
    0 ∈ divValues u v n := by
  have := g.lt
  have := big (j := j) g
  rcases test with ⟨p,r⟩|⟨p,r⟩
  · exact List.mem_map.mpr ⟨n/2,mem_divisions.mpr
      ⟨2,by decide,by decide,by omega,by omega,rfl⟩,
      ((layers g du dv) _ (by omega) (e.half (by omega))).1 (.inl ⟨p,by omega⟩)⟩
  cases j with
  | zero => omega
  | succ j =>
    have d := e.third.1
    have down := Nat.pow_dvd_pow 3 (show j+1 ≤ j+2 by omega)
    rw [next] at late
    exact block g (layers g (Nat.dvd_trans down du) (Nat.dvd_trans down dv))
      (by omega) e (.inl ⟨by omega,by omega⟩)

private def target (u j : Nat) := if 2 ∣ j then (4-u%4)%4 else 2

private theorem aligned (g : Same u v) (du : 3^(j+1) ∣ u) (dv : 3^(j+1) ∣ v)
    (hf : Follows u v a f) (e : Exact j n) (late : a+3*start u v j+v ≤ n)
    (r : n%4 = target u j) : f n = value u v n := by
  have ⟨hu,ratio,ou,ov,_,_⟩ := g
  have := big (j := j) g
  unfold target at r
  have on : On j n := by unfold On; split at r <;> omega
  have z := (layers g du dv _ (by omega) e).1 on
  have h := ((real_zero_iff hu g.lt (by omega)).mp z).2.2
  rw [z,zero_iff hf (by omega)]
  refine ⟨fun w => ((zero_iff hf (by omega)).mp w).2.2 ?_,
    fun w => ((zero_iff hf (by omega)).mp w).2.2 ?_,h⟩
  · exact guard g du dv (e.sub dv (by omega)) (by omega) (by split at r <;> omega)
  exact guard g du dv (e.sub du (by omega)) (by omega) (by split at r <;> omega)

private theorem reach (odd : u%2 = 1) (n t : Nat) :
    ∃ i ≤ 3, n%4 = (t+i*u)%4 := by
  have table : ∀ p q r : Fin 4, p.val%2 = 1 →
      ∃ i : Fin 4, q.val = (r.val+i.val*p.val)%4 := by decide +kernel
  obtain ⟨i,e⟩ := table ⟨u%4,by omega⟩ ⟨n%4,by omega⟩ ⟨t%4,by omega⟩
    (by simp only; omega)
  refine ⟨i,by omega,?_⟩
  change n%4 = (t%4+i.val*(u%4))%4 at e
  rw [Nat.mod_add_mod,Nat.add_mod t,Nat.mul_mod_mod] at e
  rw [Nat.add_mod t]
  exact e

theorem at_layer (g : Same u v) (du : 3^(j+1) ∣ u) (dv : 3^(j+1) ∣ v)
    (hf : Follows u v a f) (e : Exact j n) (late : a+3*start u v j+4*v ≤ n) :
    f n = value u v n := by
  have hu := g.pos
  have lt := g.lt
  have ov := g.equal
  let t := target u j
  have walk (i m : Nat) (size : a+3*start u v j+v+i*v ≤ m)
      (ok : Exact j m) (r : m%4 = (t+i*u)%4) : f m = value u v m := by
    induction i generalizing m with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero] at r
      have lt : t < 4 := by unfold t target; split <;> omega
      rw [Nat.mod_eq_of_lt lt] at r
      exact aligned g du dv hf ok (by omega) r
    | succ i ih =>
      rw [Nat.succ_mul i v] at size
      rw [Nat.succ_mul i u] at r
      rw [hf m (by omega),real_follows hu lt a m (by omega),
        ih (m-v) (by omega) (ok.sub dv (by omega)) (by omega),
        ih (m-u) (by omega) (ok.sub du (by omega)) (by omega)]
  obtain ⟨i,hi,r⟩ := reach g.odd n t
  have := Nat.mul_le_mul_right v hi
  exact walk i n (by omega) e r

private theorem grade (h : ¬3^k ∣ n) : ∃ j, j+1 ≤ k ∧ Exact j n := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases d : 3^k ∣ n
    · exact ⟨k,by omega,d,h⟩
    obtain ⟨j,l,e⟩ := ih d
    exact ⟨j,by omega,e⟩

theorem outside (g : Same u v) (du : 3^(k+1) ∣ u) (dv : 3^(k+1) ∣ v)
    (hf : Follows u v a f) (off : ¬3^(k+1) ∣ n) (late : a+start u v (k+1)+4*v ≤ n) :
    f n = value u v n := by
  obtain ⟨j,le,h⟩ := grade off
  have down := Nat.pow_dvd_pow 3 le
  have := start_mono (show j ≤ k by omega) u v
  exact at_layer g (Nat.dvd_trans down du) (Nat.dvd_trans down dv) hf h (by omega)

end IMark.Long.ThirdLayers
