import IMark.Research.CongruenceCone

/-!
# Two more positive congruence conditions

The larger modulus distinguishes three lifts of 57u modulo 432
and two lifts of 9u modulo 648. Together with Triple.cone these
classes give four explicit tests for a common upper bound.
-/

namespace IMark.Long.Planes.Triple

variable {u v : Nat}

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

theorem cert171 : verified 1296 3 171 (start 1296) 128 = true := by decide +kernel
theorem cert603 : verified 1296 3 603 (start 1296) 128 = true := by decide +kernel
theorem cert1035 : verified 1296 3 1035 (start 1296) 128 = true := by decide +kernel

theorem cert27 : verified 1296 3 27 (start 1296) 172 = true := by decide +kernel
theorem cert675 : verified 1296 3 675 (start 1296) 172 = true := by decide +kernel

private theorem test57 (v : Nat) (hv : v%432 = 171) :
    verified 1296 3 (v%1296) (start 1296) 128 = true := by
  have : v%1296 = 171 ∨ v%1296 = 603 ∨ v%1296 = 1035 := by omega
  rcases this with h|h|h
  · rw [h]; exact cert171
  · rw [h]; exact cert603
  rw [h]; exact cert1035

private theorem test9 (v : Nat) (hv : v%648 = 27) :
    verified 1296 3 (v%1296) (start 1296) 172 = true := by
  have : v%1296 = 27 ∨ v%1296 = 675 := by omega
  rcases this with h|h
  · rw [h]; exact cert27
  rw [h]; exact cert675

theorem cone57 (odd : u%2 = 1) (du : 3 ∣ u) (unit : ¬9 ∣ u) (ratio : 3*u ≤ v)
    (hv : v%432 = (57*u)%432) : PaperBound u v (384*(u+v)) := by
  have g : ThirdTail.Cone u v :=
    ⟨by omega,ratio,odd,by omega,du,by omega⟩
  obtain ⟨z,od,un,norm⟩ := normalize odd du unit
  have cfg : Config u v 1296 3 ((z*v)%1296) z :=
    ⟨g.pos,g.lt,by decide,by decide,by decide,od,un,norm,rfl⟩
  rw [show 384*(u+v) = 128*(3*(u+v)) by omega]
  exact cone_bound g cfg (by decide) (test57 _ (transform (z := z) (by omega) hv))

theorem cone9 (odd : u%2 = 1) (du : 3 ∣ u) (unit : ¬9 ∣ u) (ratio : 3*u ≤ v)
    (hv : v%648 = (9*u)%648) : PaperBound u v (516*(u+v)) := by
  have g : ThirdTail.Cone u v :=
    ⟨by omega,ratio,odd,by omega,du,by omega⟩
  obtain ⟨z,od,un,norm⟩ := normalize odd du unit
  have cfg : Config u v 1296 3 ((z*v)%1296) z :=
    ⟨g.pos,g.lt,by decide,by decide,by decide,od,un,norm,rfl⟩
  rw [show 516*(u+v) = 172*(3*(u+v)) by omega]
  exact cone_bound g cfg (by decide) (test9 _ (transform (z := z) (by omega) hv))

theorem family57 (hv : v%432 = 171) : PaperBound 3 v (128*v) := by
  have cfg : Config 3 v 1296 3 (v%1296) 1 :=
    ⟨by decide,by omega,by decide,by decide,by decide,by decide,by decide,rfl,by simp⟩
  have base := start_cover cfg (B := 0) (fun _ _ => parity cfg.lt (by omega) (by omega))
  exact bound cfg base (by omega) (by omega) (by decide) (test57 v hv)

theorem family9 (hv : v%648 = 27) : PaperBound 3 v (172*v) := by
  have cfg : Config 3 v 1296 3 (v%1296) 1 :=
    ⟨by decide,by omega,by decide,by decide,by decide,by decide,by decide,rfl,by simp⟩
  have base := start_cover cfg (B := 0) (fun _ _ => parity cfg.lt (by omega) (by omega))
  exact bound cfg base (by omega) (by omega) (by decide) (test9 v hv)

end IMark.Long.Planes.Triple
