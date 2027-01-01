import IMark.Research.CongruenceTriple
import IMark.Research.OddThirdTail

/-!
# A two-parameter positive family

Let u be an odd multiple of three but not of nine and let v ≥ 3u.
Whenever v ≡ 33u or 129u (mod 432), the two subtraction game with
exact divisions by two and three has the uniform bound 240(u+v).
Both subtractions may grow independently. No coprimality between
the two subtractions is required.
-/

namespace IMark.Long.Planes.Triple

variable {u v z w s : Nat}

/-- Invert u/3 modulo 432. The small finite check also gives a
normalization modulo 1296 after restoring the factor of three. -/
theorem normalize (odd : u%2 = 1) (du : 3 ∣ u) (unit : ¬9 ∣ u) :
    ∃ z, ¬2 ∣ z ∧ ¬3 ∣ z ∧ (z*u)%1296 = 3 := by
  have small : ∀ q : Fin 432, q.val%2 = 1 → ¬3 ∣ q.val →
      (q.val^35*q.val)%432 = 1 := by decide +kernel
  let q := u/3
  let z := (q%432)^35
  have inv : (z*q)%432 = 1 := by
    rw [← Nat.mul_mod_mod]
    exact small ⟨q%432,by omega⟩ (by simp only; unfold q; omega)
      (by simp only; unfold q; omega)
  have un : ¬3 ∣ z := by
    intro dz
    have := Nat.dvd_mul_right_of_dvd dz q
    omega
  have od : ¬2 ∣ z := by
    intro dz
    have := Nat.dvd_mul_right_of_dvd dz q
    omega
  refine ⟨z,od,un,?_⟩
  rw [show u = 3*q by unfold q; omega,Nat.mul_left_comm]
  omega

theorem transform {k : Nat} (e : (z*u)%w = 3)
    (h : v%w = (k*u)%w) : (z*v)%w = (k*3)%w := by
  calc (z*v)%w
    _ = (z*(v%w))%w := (Nat.mul_mod_mod _ _ _).symm
    _ = (z*(k*u))%w := by rw [h,Nat.mul_mod_mod]
    _ = (k*3)%w := by rw [Nat.mul_left_comm,← Nat.mul_mod_mod k (z*u),e]

theorem cone_bound {j : Nat} (g : ThirdTail.Cone u v) (cfg : Config u v w 3 s z)
    (hj : 0 < j) (ok : verified w 3 s (start w) j = true) :
    PaperBound u v (j*(3*(u+v))) := by
  have base := start_cover cfg (fun _ h => ThirdTail.parity g h)
  exact bound cfg base (by omega) (by omega) hj ok

theorem cone (odd : u%2 = 1) (du : 3 ∣ u) (unit : ¬9 ∣ u) (ratio : 3*u ≤ v)
    (hv : v%432 = (33*u)%432 ∨ v%432 = (129*u)%432) :
    PaperBound u v (240*(u+v)) := by
  have g : ThirdTail.Cone u v :=
    ⟨by omega,ratio,odd,by omega,du,by omega⟩
  obtain ⟨z,od,un,norm⟩ := normalize odd du unit
  have eq : (z*u)%432 = 3 := by omega
  have cfg : Config u v 432 3 ((z*v)%432) z :=
    ⟨g.pos,g.lt,by decide,by decide,by decide,od,un,eq,rfl⟩
  rw [show 240*(u+v) = 80*(3*(u+v)) by omega]
  apply cone_bound g cfg (by decide)
  rcases hv with h|h
  · rw [transform eq h]; exact cert99
  rw [transform eq h]; exact cert387

end IMark.Long.Planes.Triple
