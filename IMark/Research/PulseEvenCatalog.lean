import IMark.Research.PulseEven
import IMark.Research.RayActual23

/-!
# Which steps survive on a finite ternary catalogue?

For a positive integer D, observe losing multiples of five and losses
one below multiples of 10*D. Under a catalogue representation these
occur arbitrarily late, for D coprime to three, exactly when some
label is divisible by D. A catalogue for the actual game must have
an even label. Cofinality for every power of two is equivalent to
pointwise convergence. Only the first two powers are settled here.
-/

namespace IMark.Long.Pulse.Even

open SparseWaves.RayCode23

variable {S : Nat → Prop} {D n : Nat}

def Frequent (D : Nat) : Prop :=
  ∀ N, ∃ x, N ≤ x ∧ value 2 3 x = 0 ∧ (5 ∣ x ∨ 10*D ∣ x+1)

theorem twice : Frequent 2 := by
  intro N
  obtain ⟨x,l,_,m⟩ := interval (N := N+9) (by omega)
  exact ⟨x,by omega,m⟩

theorem once : Frequent 1 := by
  intro N
  obtain ⟨x,l,z,d⟩ := twice N
  exact ⟨x,l,z,by omega⟩

private theorem label_of_late (p : Represents S (value 2 3)) (co : D.Coprime 3)
    (many : Frequent D) : ∃ r, S r ∧ D ∣ r := by
  obtain ⟨b,o⟩ := p.off
  obtain ⟨⟨_,h⟩,a,w⟩ := p
  obtain ⟨x,lo,z,div⟩ := many (a+b+10)
  have dx : 10*D ∣ x+1 := div.resolve_left (fun d => o x (by omega) d z)
  have ten : 10 ∣ x+1 := Nat.dvd_trans (Nat.dvd_mul_right _ _) dx
  have e := (four _ (by omega : x%5=4)).mp ((w _ (by omega)).mp z)
  rcases e with ⟨r,hr,j,eq⟩ | link
  · refine ⟨r,hr,?_⟩
    rw [eq,Nat.mul_left_comm,show 90 = 10*3^2 by decide,Nat.mul_assoc,
      ← Nat.mul_assoc (3^2),← Nat.pow_add] at dx
    exact (co.pow_right _).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10) dx)
  have := h.family.shape _ link.1
  omega

/-- A fixed label supplies a full tail of a geometric sequence. -/
theorem label_ray (p : Represents S (value 2 3)) {r : Nat} (hr : S r) :
    ∃ B, ∀ j, B ≤ j → value 2 3 (3^j*(90*r)-1) = 0 := by
  obtain ⟨⟨_,h⟩,a,w⟩ := p
  have prim := h.primitive _ hr
  refine ⟨a,?_⟩
  intro j hj
  have lt := Nat.lt_pow_self (n := j) (a := 3) (by decide)
  have up := Nat.le_mul_of_pos_right (3^j) (by omega : 0 < 90*r)
  exact (w _ (by omega)).mpr ((h.read prim j).mpr hr)

theorem catalogue (p : Represents S (value 2 3)) (co : D.Coprime 3) :
    Frequent D ↔ ∃ r, S r ∧ D ∣ r := by
  refine ⟨label_of_late p co,?_⟩
  rintro ⟨r,hr,dv⟩ N
  obtain ⟨B,ray⟩ := label_ray p hr
  have prim := (Classical.choose_spec p.1).primitive _ hr
  let j := B+N
  have lt := Nat.lt_pow_self (n := j) (a := 3) (by decide)
  have up := Nat.le_mul_of_pos_right (3^j) (by omega : 0 < 90*r)
  have size : N+1 ≤ 3^j*(90*r) := by unfold j at *; omega
  refine ⟨3^j*(90*r)-1,by omega,ray j (by unfold j; omega),.inr ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul (by decide : 10 ∣ 90) dv) _

theorem even_label (p : Represents S (value 2 3)) : ∃ r, S r ∧ 2 ∣ r :=
  (catalogue p (by decide)).mp twice

theorem failure_iff :
    ¬ Rank.Pointwise 2 3 ↔ ∃ S, Represents S (value 2 3) ∧
      (∃ r, S r ∧ 2 ∣ r) ∧ ∀ T, Represents T (value 2 3) → S = T := by
  constructor
  · intro h
    obtain ⟨s,p,_,uniq⟩ := actual_iff.mp h
    exact ⟨s,p,even_label p,uniq⟩
  rintro ⟨s,p,⟨r,hr,_⟩,uniq⟩
  exact actual_iff.mpr ⟨s,p,⟨r,hr⟩,uniq⟩

theorem all_steps (pw : Rank.Pointwise 2 3) (D : Nat) : Frequent D := by
  intro N
  obtain ⟨x,l,d,z⟩ := (Stars.pointwise_iff_five (Or.inr ⟨rfl,rfl⟩)).mp pw N
  exact ⟨x,l,z,.inl d⟩

theorem powers_iff : Rank.Pointwise 2 3 ↔ ∀ j, Frequent (2^j) := by
  refine ⟨fun pw _ => all_steps pw _,?_⟩
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨s,p,_,_⟩ := failure_iff.mp fail
  obtain ⟨m,h⟩ := p.1
  have co := (by decide : Nat.Coprime 2 3).pow_left m
  obtain ⟨r,hr,dv⟩ := (catalogue p co).mp (all _)
  have prim := h.primitive _ hr
  have := Nat.le_of_dvd (by omega : 0 < r) dv
  have := h.bound _ hr
  have := Nat.lt_pow_self (n := m) (a := 2) (by decide)
  omega

end IMark.Long.Pulse.Even
