import IMark.Research.OutcomeTail
import IMark.Research.OutcomeDichotomy
import IMark.Research.TernaryShellCount
import IMark.Research.Transfer14FrontAdvance
import IMark.Research.Transfer14FrontFixedCert14
import IMark.Research.Transfer14FrontFixedCert23

/-!
# Transport without a sparsity assumption

An extra zero is a true zero outside the two ordinary residues u,v
modulo five. The scored jump and its exceptional clock cases yield
transport to any sufficiently high multiplicative interval. All constants
in the transport are independent of the heap, target and starting history.
-/

namespace IMark.Long.OutcomeLoss

open Rank PhaseDensity Density IMark.GrowthDisk PebbleScale

variable {u v : Nat}

def extra (u v x : Nat) : Prop := ¬ Matching.Ideal u v x ∧ value u v x = 0

theorem of_center (g : Star u v) (m : Nat) (h : value u v (5*m) = 0) :
    extra u v (5*m) := ⟨by unfold Matching.Ideal; have := g.pos; omega,h⟩

def error := 78732 * 52388480

def start := 78732 * (128*54000+52388480+1)

/-- The interval multiplier and the bound on the dyadic exponent
are the same for both games. -/
theorem transport (g : Star u v) (x n : Nat) (hx : start ≤ x)
    (hxn : x ≤ n) (he : extra u v x) :
    ∃ y w j : Nat, n ≤ y ∧ y < 3457*n ∧ extra u v y ∧ w ≤ 7 ∧
      2^w*y ≤ 3^j*(x+error) ∧ 3^j*x ≤ 2^w*y + 3^j*error := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Front.Config.climb_bound (Front.Config.advance_fixed Front14.jump Front14.fixed)
      Front14.init x n hx hxn he
  · exact Front.Config.climb_bound (Front.Config.advance_fixed Front23.jump Front23.fixed)
      Front23.init x n hx hxn he

theorem dense_of_pointwise (g : Star u v) (h : Pointwise u v) :
    ShellDenseAt (extra u v) 5 7 3457 :=
  shellDenseAt_centers g (transport g) (of_center g) h

private theorem often_of_cheap (sg : Star u v)
    (h : Cheap (deficit u v)) : Often (extra u v) := by
  let g : Front.Config := ⟨u,v,fun _ _ => 0⟩
  intro M
  obtain ⟨K,f⟩ := sparse_mismatch sg h M
  refine ⟨K,?_⟩
  intro R
  obtain ⟨n,hn,_,cap⟩ := f R
  obtain ⟨L,hl,mem⟩ := Front.Config.select g n (M*n-n)
  refine ⟨n,hn,L,Nat.le_trans hl cap,?_⟩
  intro x
  rw [mem]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,by omega,h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,by omega,h₃⟩

theorem often_iff_failure (g : Star u v) : Often (extra u v) ↔ ¬ Pointwise u v := by
  constructor
  · intro h hp
    exact (dense_of_pointwise g hp).not_often h
  · intro h
    obtain ⟨b,c,rare⟩ := (Stars.failure_iff_rare g).mp h
    let cfg : Front.Config := ⟨u,v,fun _ _ => 0⟩
    intro M
    obtain ⟨K,f⟩ := Front.Config.sparse (g := cfg) rare M
    exact ⟨K,fun R => ⟨R+1,by omega,f _ (by omega)⟩⟩

theorem dense_iff_pointwise (g : Star u v) :
    ShellDenseAt (extra u v) 5 7 3457 ↔ Pointwise u v :=
  ⟨fun h => Classical.byContradiction fun no =>
     h.not_often ((often_iff_failure g).mpr no),
   dense_of_pointwise g⟩

theorem no_cheap (g : Star u v) (p : Pointwise u v) : ¬ Cheap (deficit u v) := by
  intro h
  exact (dense_of_pointwise g p).not_often
    (often_of_cheap g h)

end IMark.Long.OutcomeLoss
