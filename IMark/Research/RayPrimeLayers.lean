import IMark.Research.RayPrimeDigits
import IMark.Research.ExactThird
import IMark.Certificate

/-!
# Necessary digit bases from the two lowest exact layers

For the entire odd congruence family of ThirdTail.Cone, any automatic
observation distinguishing the values 1 and 2 requires a power-of-two
base. When both steps are divisible by nine, even the win/loss bit
requires a power-of-two base.
-/

namespace IMark.Long.SixWaves.Digits

open GrowthBad Complexity ThirdLayers ThirdTail Tracks

variable {b u v n : Nat} {f : Nat → Nat}

theorem doubled (g : Cone u v) (large : u+v ≤ n) (unit : ¬3 ∣ n) :
    value u v (2*n) = if value u v n = 1 then 2 else 1 := by
  have pos := g.pos
  have lt := g.lt
  have odd := g.odd
  have same := g.same
  have left := g.left
  have right := g.right
  have e : value u v (2*n) = mex [0,0,value u v n] := by
    rw [real_follows pos lt 0 _ (by omega),
      (parity g (n := 2*n-v) (by omega) (by omega)).mpr (by omega),
      (parity g (n := 2*n-u) (by omega) (by omega)).mpr (by omega)]
    simp [divValues,divisions,show 2 ∣ 2*n by omega,show ¬3 ∣ 2*n by omega,
      show 0 < 2*n by omega]
  rw [e]
  split
  · rename_i h
    rw [h]
    decide
  rename_i h
  exact (Bits.mex_eq_one_iff _).mpr ⟨by simp,by simp [Ne.symm h]⟩

theorem observe_two (g : Cone u v) (sep : f 1 ≠ f 2) :
    Alternates 2 3 (u+v) (fun n => f (value u v (2*n))=f 1) := by
  have read (x : Nat) (h : u+v ≤ x) (d : ¬3 ∣ x) :
      f (value u v (2*x)) = f 1 ↔ value u v x ≠ 1 := by
    rw [doubled g h d]
    split <;> simp_all [Ne.symm sep]
  constructor
  · intro x y a c i j d e
    simp only [read x a d,read y c e,(parity g a d).mpr i,(parity g c e).mpr j]
  intro x a d
  rw [read (2*x) (by omega) (by omega),read x a d,doubled g a d]
  split <;> omega

theorem observation_base (g : Cone u v) (hb : 1 < b) (sep : f 1 ≠ f 2)
    (a : Automatic b (fun n => f (value u v n))) : ∃ k, b=2^k :=
  (observe_two g sep).base hb (.inl rfl) (.inr rfl) (by decide)
    ((Readable.from_machine a (· = f 1)).times (by decide : 0 < 2))

theorem second_layer (g : Cone u v) (du : 9 ∣ u) (dv : 9 ∣ v) :
    Alternates 2 3 v (fun n => value u v (3*n)=0) := by
  have odd := g.odd
  have same := g.same
  have lt := g.lt
  have h := (ExactThird.layers g (j := 1) du dv).2 (by decide)
  have ex (x : Nat) (d : ¬3 ∣ x) : Exact 1 (3*x) := exact_mul d
  constructor
  · intro x y _ _ i j d e
    exact iff_of_false ((h _ (ex _ d)).1 (by omega)) ((h _ (ex _ e)).1 (by omega))
  intro x large d
  have exactOrder := ex (2*x) (by omega)
  have right := (h _ (exactOrder.sub dv (by omega))).1 (by omega)
  have left := (h _ (exactOrder.sub du (by omega))).1 (by omega)
  have third : value u v (2*x) ≠ 0 := by
    intro z
    have := even g (by omega) (by omega) z
    omega
  rw [real_zero_iff g.pos lt (by omega)]
  constructor
  · rintro ⟨_,_,free⟩ z
    exact free (List.mem_map.mpr ⟨3*x,mem_divisions.mpr
      ⟨2,by decide,by decide,by omega,by omega,by omega⟩,z⟩)
  intro no
  refine ⟨right,left,?_⟩
  intro gate
  rcases gate_cases gate with ⟨_,z⟩|⟨_,z⟩
  · exact no (by rwa [show 3*(2*x)/2=3*x by omega] at z)
  exact third (by rwa [show 3*(2*x)/3=2*x by omega] at z)

theorem outcome_base (g : Cone u v) (du : 9 ∣ u) (dv : 9 ∣ v) (hb : 1 < b)
    (a : Readable b (fun n => value u v n=0)) : ∃ k, b=2^k :=
  (second_layer g du dv).base hb (.inl rfl) (.inr rfl) (by decide)
    (a.times (by decide : 0 < 3))

end IMark.Long.SixWaves.Digits
