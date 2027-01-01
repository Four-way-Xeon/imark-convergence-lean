import IMark.Research.ThirdCycles

/-!
# A positive family at every common order of three

Take positive odd x < y with x not divisible by three and x ≡ y
modulo twelve. For every k > 0 the steps u=3^k x and v=3^k y
admit a uniform settling time
  6^k * 10*u*v*(v-u) + 22*v.
Both the common power and the reduced steps are arbitrary.
-/

namespace IMark.Long.ThirdLayers

open Tracks ThirdResidues

variable {u v a k x y b n : Nat} {f : Nat → Nat}

private theorem bits_back (g : Same u v) (hf : Follows u v b f) {L : Nat} (h : b+v ≤ L) :
    Back u v L (fun n => ¬ (f n = 0 ↔ value u v n = 0)) := by
  intro n large bad
  by_cases x : f (n-u) = 0 ↔ value u v (n-u) = 0
  · right
    intro y
    apply bad
    rw [zero_iff hf (by omega),real_zero_iff g.pos g.lt (by omega)]
    simp only [ne_eq,x,y]
  exact .inl x

private theorem values_back (g : Same u v) (hf : Follows u v b f) {L : Nat} (h : b+v ≤ L) :
    Back u v L (fun n => f n ≠ value u v n) := by
  intro n large bad
  by_cases x : f (n-u) = value u v (n-u)
  · right
    intro y
    apply bad
    rw [hf n (by omega),real_follows g.pos g.lt b n (by omega),x,y]
  exact .inl x

theorem bits (g : Aligned u v a x y) (hf : Follows u v b f)
    (late : b+start u v (a+1)+11*v ≤ n) : f n = 0 ↔ value u v n = 0 := by
  apply Classical.byContradiction
  intro bad
  have size := big (j := a+1) g.steps
  obtain ⟨m,hm,err,gate⟩ :=
    stop g true (bits_back g.steps hf (by omega : b+v ≤ b+start u v (a+1)))
      (by omega) late bad
  exact err (iff_of_false
    (fun z => ((zero_iff hf (by omega)).mp z).2.2 gate)
    (fun z => ((real_zero_iff g.steps.pos g.steps.lt (by omega)).mp z).2.2 gate))

def cost (u v k : Nat) := start u v k + 22*v

theorem full (g : Aligned u v a x y) (hf : Follows u v b f)
    (late : b+cost u v (a+1) ≤ n) : f n = value u v n := by
  apply Classical.byContradiction
  intro bad
  unfold cost at late
  obtain ⟨m,hm,err,z⟩ :=
    stop g false (values_back g.steps hf (by omega : b+v ≤ b+start u v (a+1)+11*v))
      (by omega) (n := n) (by omega) bad
  exact err (((bits g hf hm).mpr z).trans (show value u v m = 0 from z).symm)

theorem bound (g : Aligned u v a x y) : PaperBound u v (cost u v (a+1)) := by
  refine ⟨by unfold cost; omega,?_⟩
  intro b f h hf hh n late _
  exact (full g hf.1 late).trans (full g hh.1 late).symm

theorem family (kpos : 0 < k) (lt : x < y) (odd : x%2 = 1)
    (unit : ¬3 ∣ x) (eq : y%12 = x%12) :
    PaperBound (3^k*x) (3^k*y) (cost (3^k*x) (3^k*y) k) := by
  cases k with
  | zero => omega
  | succ a =>
    have pow : 0 < 3^(a+1) := Nat.pow_pos (by decide)
    have dvd : 3 ∣ 3^(a+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
    have same : Same (3^(a+1)*x) (3^(a+1)*y) := by
      refine ⟨Nat.mul_pos pow (by omega),Nat.mul_lt_mul_of_pos_left lt pow,?_,?_,
        Nat.dvd_mul_right_of_dvd dvd _,Nat.dvd_mul_right_of_dvd dvd _⟩
      · rw [Nat.mul_mod,pow_odd,odd]
      rw [Nat.mul_mod,Nat.mul_mod (3^(a+1)) x,show y%4=x%4 by omega]
    exact bound ⟨same,rfl,rfl,odd,unit,eq⟩

theorem equal_mod36 (odd : u%2 = 1) (du : 3 ∣ u) (unit : ¬9 ∣ u)
    (lt : u < v) (eq : v%36 = u%36) :
    PaperBound u v (cost u v 1) := by
  have h := family (k := 1) (x := u/3) (y := v/3)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  rwa [show 3^1*(u/3) = u by omega,show 3^1*(v/3) = v by omega] at h

end IMark.Long.ThirdLayers
