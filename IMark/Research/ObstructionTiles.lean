import IMark.Research.EvenMixed
import IMark.Research.ThirdMixed
import IMark.Research.OddDichotomy

/-!
# Arithmetic obstructions on a square of residues

The test only uses the two subtraction steps modulo 144. Each of
its outcomes is justified by a theorem for arbitrary positive steps.
It does not test game values over a finite prefix.
-/

namespace IMark.Long.ObstructionTiles

variable {u v k x y c : Nat}

def scaled (k x y : Nat) : Bool :=
  x%k == 0 && y%k == 0 &&
    ((x+y)%(2*k) != 0 || (x%(2*k) == k && x%3 != y%3))

def excluded (x y : Nat) : Bool :=
  (x+y)%12 == 0 ||
  (x%2 == 0 && (x+y)%6 == 0) ||
  ((x+y)%18 == 0 && x%3 != 0) ||
  (x%2 == 1 && y%2 == 1 && x%3 != y%3 &&
    ((x+y)%4 == 0 || (x+y)%9 == 0 || (3*x+y)%9 == 0 || (x+3*y)%9 == 0)) ||
  (x%3 == 0 && y%3 == 0 && (x+y)%2 == 1) ||
  scaled 2 x y || scaled 4 x y || scaled 8 x y

private theorem obstruction (hu : 0 < u) (hv : u < v)
    (hk : 0 < k) (even : 2 ∣ k) (h : scaled k u v) (c : Nat) :
    ¬ PaperBound u v c := by
  simp only [scaled,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨du,dv⟩,choice⟩ := h
  obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero du
  obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero dv
  have pa := Nat.pos_of_mul_pos_left hu
  have lt := (Nat.mul_lt_mul_left hk).mp hv
  by_cases mixed : (a+b)%2 = 1
  · exact EvenOrbit.mixed pa lt hk even mixed c
  have parity : 2 ∣ a+b := by omega
  have sum : 2*k ∣ k*a+k*b := by
    rw [← Nat.mul_add,Nat.mul_comm 2]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) parity
  obtain ⟨odd,diff⟩ := choice.resolve_left (by exact fun f => f (Nat.mod_eq_zero_of_dvd sum))
  have oa : a%2 = 1 := by
    apply Classical.byContradiction
    intro no
    have da : 2 ∣ a := by omega
    have dz : 2*k ∣ k*a := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) da
    have := Nat.mod_eq_zero_of_dvd dz
    omega
  have sep : a%3 ≠ b%3 := by
    intro eq
    apply diff
    rw [Nat.mul_mod,Nat.mul_mod k b,eq]
  exact EvenScaleParity.no_bound pa lt hk even oa (by omega) sep c

private theorem stable (h : k = 2 ∨ k = 4 ∨ k = 8)
    (a : u%144 = x%144) (b : v%144 = y%144) :
    scaled k x y → scaled k u v := by
  simp only [scaled,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  rcases h with rfl|rfl|rfl <;> omega

/-- Soundness for all translates of each residue pair. -/
theorem sound (hu : 0 < u) (hv : u < v)
    (a : u%144 = x%144) (b : v%144 = y%144) (h : excluded x y) (c : Nat) :
    ¬ PaperBound u v c := by
  simp only [excluded,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  rcases h with ((((((z|z)|z)|z)|z)|z)|z)|z
  · exact SumSix.twelve hu hv (by omega) c
  · exact SumSix.even_steps hu hv (by omega) (by omega) c
  · exact SumSix.eighteen hu hv (by omega) (by omega) c
  · intro bound
    have split : OddPulse.Split u v := ⟨hu,hv,by omega,by omega,by omega⟩
    have good := (OddPulse.necessary split bound).1
    obtain ⟨_,_,_,_⟩ := good
    omega
  · exact ThirdOrbit.mixed hu hv (by omega) (by omega) (by omega) c
  · exact obstruction hu hv (k := 2) (by decide) (by decide) (stable (by decide) a b z) c
  · exact obstruction hu hv (k := 4) (by decide) (by decide) (stable (by decide) a b z) c
  · exact obstruction hu hv (k := 8) (by decide) (by decide) (stable (by decide) a b z) c

def mask (i : Nat) := excluded (i/144+1) (i%144+1)

def codes := (List.range (144*144)).filter mask

set_option maxRecDepth 28000 in
set_option maxHeartbeats 3000000 in
theorem code_count : codes.length = 8496 := by decide +kernel

end IMark.Long.ObstructionTiles
