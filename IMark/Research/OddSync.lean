import IMark.Research.OddZeroSync

/-!
# Uniform convergence for split odd pairs without multiples of nine

Once the outcomes agree, disagreement on the full values at an odd
heap can travel backwards by only one two-move increment. This
increment is divisible by three and not by nine. In nine successive
positions one is 9 modulo 27, hence is a known zero. The resulting
criterion uses the four congruence exclusions and a single finite
interval in the true outcome sequence.
-/

namespace IMark.Long.OddPulse

open Tracks

variable {u v a L n m d k : Nat} {f : Nat → Nat}

def increment (u v : Nat) :=
  if 3 ∣ u then 2*u else if 3 ∣ v then 2*v else u+v

private theorem unique (g : Split u v) (hu : ¬ 9 ∣ u) (hv : ¬ 9 ∣ v) (good : Good u v) :
    increment u v ≤ 2*v ∧ 3 ∣ increment u v ∧ ¬ 9 ∣ increment u v ∧
    ∀ p q, (p = u ∨ p = v) → (q = u ∨ q = v) → 3 ∣ p+q → p+q = increment u v := by
  obtain ⟨_,lt,_,_,sep⟩ := g
  unfold Good at good
  unfold increment
  split
  · refine ⟨by omega,by omega,by omega,?_⟩
    intro p q hp hq h
    omega
  split
  · refine ⟨by omega,by omega,by omega,?_⟩
    intro p q hp hq h
    omega
  have sum : 3 ∣ u+v := by
    have : (u%3 = 1 ∧ v%3 = 2) ∨ (u%3 = 2 ∧ v%3 = 1) := by omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
    rcases this with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> decide
  refine ⟨by omega,sum,good.2.1,?_⟩
  intro p q hp hq h
  omega

private theorem reach (hn : 3 ∣ n) (hd : 3 ∣ d) (hnine : ¬9 ∣ d) :
    ∃ i ≤ 8, n%27 = (i*d+9)%27 := by
  have table : ∀ x y : Fin 27, 3 ∣ x.val → 3 ∣ y.val → ¬9 ∣ y.val →
      ∃ j : Fin 9, x.val = (j.val*y.val+9)%27 := by decide +kernel
  obtain ⟨j,e⟩ := table ⟨n%27,by omega⟩ ⟨d%27,by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega)
  refine ⟨j,by omega,?_⟩
  change n%27 = (j.val*(d%27)+9)%27 at e
  rw [Nat.add_mod,Nat.mul_mod] at e ⊢
  simpa only [Nat.mod_mod] using e

theorem back (g : Split u v) (hf : Follows u v a f)
    (late : a+v ≤ n) (bad : f n ≠ value u v n) :
    ∃ p, (p = u ∨ p = v) ∧ f (n-p) ≠ value u v (n-p) := by
  by_cases l : f (n-u) = value u v (n-u)
  · refine ⟨v,.inr rfl,?_⟩
    intro r
    apply bad
    rw [hf n late,real_follows g.pos g.lt a n late,l,r]
  exact ⟨u,.inl rfl,l⟩

theorem odd_bad (h : Extinct u v L) (g : Split u v) (good : Good u v)
    (hf : Follows u v a f) (late : a+bitCost v L ≤ n) (odd : ¬ 2 ∣ n)
    (bad : f n ≠ value u v n) : 3 ∣ n ∧ ¬ (9 ∣ n ∧ ¬ 27 ∣ n) := by
  have closed : ¬ Level n := by
    intro lv
    have z := h.open_zero g (n := n) (by unfold bitCost at late; omega) ⟨odd,lv⟩
    exact bad (((h.agree g good hf late).mpr z).trans z.symm)
  unfold Level at closed
  omega

private theorem odd_agree (h : Extinct u v L) (g : Split u v) (good : Good u v)
    (hu : ¬ 9 ∣ u) (hv : ¬ 9 ∣ v) (hf : Follows u v a f)
    (late : a+bitCost v L+16*v ≤ n) (odd : ¬ 2 ∣ n) : f n = value u v n := by
  apply Classical.byContradiction
  intro bad
  let d := increment u v
  have ⟨lim,three,nine,one⟩ := unique g hu hv good
  change d ≤ 2*v at lim
  have all (i : Nat) (hi : i ≤ 8) : f (n-i*d) ≠ value u v (n-i*d) ∧ ¬2 ∣ n-i*d := by
    induction i with
    | zero => simpa using And.intro bad odd
    | succ i ih =>
      obtain ⟨diff,parity⟩ := ih (by omega)
      have size := Nat.mul_le_mul (show i ≤ 7 by omega) lim
      have lt := g.lt
      have ou := g.odd₁
      have ov := g.odd₂
      obtain ⟨p,hp,bp⟩ := back g hf (by omega) diff
      obtain ⟨q,hq,bq⟩ := back g hf (by omega) bp
      have e := (odd_bad h g good hf (by omega) parity diff).1
      have e' := (odd_bad h g good hf (by omega) (by omega) bq).1
      have eq : p+q = d := one p q hp hq (by omega)
      rw [Nat.succ_mul,show n-(i*d+d) = n-i*d-p-q by omega]
      exact ⟨bq,by omega⟩
  obtain ⟨i,hi,res⟩ := reach (odd_bad h g good hf (by omega) odd bad).1 three nine
  have size := Nat.mul_le_mul hi lim
  obtain ⟨diff,parity⟩ := all i hi
  have hno := (odd_bad h g good hf (by omega) parity diff).2
  change n%27 = (i*d+9)%27 at res
  omega

def cost (v L : Nat) := 18*L+60*v

/-- Arbitrary prediction histories are allowed in this pointwise
agreement estimate. -/
theorem Extinct.full (h : Extinct u v L) (g : Split u v) (good : Good u v)
    (hu : ¬ 9 ∣ u) (hv : ¬ 9 ∣ v) (hf : Follows u v a f)
    (late : a+cost v L ≤ n) : f n = value u v n := by
  have sufficient : a+bitCost v L+17*v ≤ n := by unfold cost at late; unfold bitCost; omega
  by_cases odd : ¬2 ∣ n
  · exact odd_agree h g good hu hv hf (by omega) odd
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,hp,err⟩ := back g hf (by omega) bad
  have ⟨_,lt,ou,ov,_⟩ := g
  exact err (odd_agree h g good hu hv hf (by omega) (by omega))

theorem bound (g : Split u v) (good : Good u v) (hu : ¬ 9 ∣ u) (hv : ¬ 9 ∣ v)
    (dry : Dry u v L) : PaperBound u v (cost v L) := by
  have h := (dry_iff g).mp dry
  refine ⟨by unfold cost; omega,?_⟩
  intro a f f' hf hf' m late _
  exact (h.full g good hu hv hf.1 late).trans (h.full g good hu hv hf'.1 late).symm

theorem classification (g : Split u v) (hu : ¬ 9 ∣ u) (hv : ¬ 9 ∣ v) :
    (∃ c, PaperBound u v c) ↔ Good u v ∧ ∃ L, Dry u v L := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨good,ext⟩ := necessary g hc
    exact ⟨good,v+c,(dry_iff g).mpr ext⟩
  rintro ⟨good,L,dry⟩
  exact ⟨_,bound g good hu hv dry⟩

end IMark.Long.OddPulse
