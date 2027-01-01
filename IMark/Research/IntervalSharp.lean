import IMark.Research.IntervalUnit

/-!
# Sharpness of the single-step bound

With a single divisor, two binary seeds are enough to attain
the optimum. Their outcomes are complementary up to a decisive
division. The scores at that division are still distinct.
-/

namespace IMark.Driven.IntervalSteps

namespace UnitStep

variable {R : Rules} {d q n m a k : Nat} {f g : Nat → Nat}

theorem before_free (c : UnitStep R d) (div : d ∣ n+1) : k ∉ R.inputs n := by
  intro p
  obtain ⟨q,_,eq,_⟩ := c.input.mp p
  have dvd : d ∣ n := by rw [eq];exact Nat.dvd_mul_right _ _
  have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_iff_right dvd).mpr div)
  have := c.divisor
  omega

theorem true_zero (R : Rules) : R.value 0=0 := by
  rw [R.value_eq,mex_eq_zero_iff]
  intro p
  obtain ⟨y,h,_⟩ := List.mem_map.mp p
  exact Nat.not_lt_zero _ (R.smaller h)

theorem early (c : UnitStep R d) (small : n<2*d) :
    R.value n=0 ↔ n%2=0 := by
  have h := (R.true_legal 0).1
  have first : R.value 1 ≠ 0 := fun eq =>
    ((c.outcome h (Nat.zero_le 0)).mp eq).1 (true_zero R)
  induction n with
  | zero => simp [true_zero]
  | succ n ih =>
    have safe : 0 ∉ R.inputs (n+1) := by
      intro p
      obtain ⟨x,pos,e,z⟩ := c.input.mp p
      have lo : x<2 := Nat.lt_of_mul_lt_mul_left (by omega : d*x<d*2)
      rw [show x=1 by omega] at z
      contradiction
    have e := ih (by omega)
    rw [c.outcome h (Nat.zero_le _),and_iff_left safe]
    apply (not_congr e).trans
    omega

theorem decisive (c : UnitStep R d) :
    R.value (2*d-1) ≠ 0 ∧ R.value (2*d) ≠ 0 ∧ R.value (2*d+1)=0 := by
  have hd := c.divisor
  have h := (R.true_legal 0).1
  have one : R.value (2*d-1) ≠ 0 := by rw [ne_eq,c.early (by omega)];omega
  have gate : 0 ∈ R.inputs (2*d) :=
    c.input.mpr ⟨2,by decide,Nat.mul_comm _ _,(c.early (by omega)).mpr (by decide)⟩
  have two : R.value (2*d) ≠ 0 := by
    have eq := (c.outcome h (Nat.zero_le (2*d-1))).mp
    rw [Nat.sub_add_cancel (by omega : 1≤2*d)] at eq
    exact fun e => (eq e).2 gate
  exact ⟨one,two,(c.outcome h (Nat.zero_le _)).mpr ⟨two,c.next_free (Nat.dvd_mul_left _ _)⟩⟩

theorem clear (c : UnitStep R d) (l : d*(2*d-2)<n) (r : n<d*(2*d+1)) :
    0 ∉ R.inputs n := by
  intro p
  obtain ⟨x,_,e,z⟩ := c.input.mp p
  rw [e] at l r
  have lo := Nat.lt_of_mul_lt_mul_left l
  have hi := Nat.lt_of_mul_lt_mul_left r
  obtain ⟨h₁,h₂,_⟩ := c.decisive
  rcases (by omega : x=2*d-1 ∨ x=2*d) with h|h <;> rw [h] at z <;> contradiction

theorem opposite (c : UnitStep R d) (ha : a=d*(2*d-2))
    (hf : R.Follows a f) (hg : R.Follows a g)
    (init : f a=0) (other : g a ≠ 0) (l : a≤n) (r : n<d*(2*d+1)) :
    f n=0 ↔ g n ≠ 0 := by
  induction n with
  | zero =>
    rw [show a=0 by omega] at init other
    exact iff_of_true init other
  | succ n ih =>
    by_cases eq : n+1=a
    · rw [eq];exact iff_of_true init other
    have safe := c.clear (by omega : d*(2*d-2)<n+1) r
    rw [c.outcome hf (by omega),ne_eq (g _),c.outcome hg (by omega),
        and_iff_left safe,and_iff_left safe]
    exact not_congr (ih (by omega) (by omega))

theorem last_one (c : UnitStep R d) (hf : R.Follows a f) (le : a≤n)
    (div : d ∣ n+2) (nz : f (n+1) ≠ 0) : f (n+1)=1 := by
  have empty (k : Nat) : k ∉ R.inputs (n+1) := c.before_free div
  have prev : f n=0 := by
    by_cases e : f n=0
    · exact e
    exact False.elim (nz ((c.outcome hf le).mpr ⟨e,empty _⟩))
  by_cases high : 1<f (n+1)
  · rw [hf _ (by rw [c.width];omega)] at high
    rcases c.reach.mp (mem_of_lt_mex high) with e|e
    · omega
    exact False.elim (empty 1 e)
  omega

theorem split_gate (c : UnitStep R d) (hf : R.Follows a f) (hg : R.Follows a g)
    (le : a≤n) (mul : n+2=d*q) (z : R.value q=0)
    (zero : f (n+1)=0) (nz : g (n+1) ≠ 0) : f (n+2) ≠ g (n+2) := by
  have hd := c.divisor
  have div : d ∣ n+2 := by rw [mul];exact Nat.dvd_mul_right _ _
  have prev := c.last_one hg le div nz
  have one : f (n+2)=1 := by
    have nonzero : f (n+2) ≠ 0 := fun e => ((c.outcome hf (by omega)).mp e).1 zero
    by_cases high : 1<f (n+2)
    · rw [hf _ (by rw [c.width];omega)] at high
      rcases c.reach.mp (mem_of_lt_mex high) with e|e
      · omega
      obtain ⟨x,_,y,p⟩ := c.input.mp e
      rw [Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (y.symm.trans mul)] at p
      omega
    omega
  rw [one,hg _ (by rw [c.width];omega)]
  intro bad
  have mem := c.reach.mpr (Or.inl prev : g (n+1)=1 ∨ 1 ∈ R.inputs (n+2))
  apply mex_not_mem _
  rw [← bad]
  exact mem

theorem final_error (c : UnitStep R d) :
    let a := d*(2*d-2)
    ∃ f g, R.Legal a f ∧ R.Legal a g ∧ f (a+3*d) ≠ g (a+3*d) := by
  let a := d*(2*d-2)
  have hd := c.divisor
  have p : 0<a := Nat.mul_pos (by omega) (by omega)
  let f := R.raw a (fun _ => 0)
  let g := Clock.ones R a
  have w := c.width
  have hf : R.Legal a f := by
    refine ⟨R.raw_follows _ _,?_⟩
    intro m _ l
    rw [show f m=0 from R.raw_seed _ l];omega
  have hg : R.Legal a g := Clock.legal (by omega)
  have z : f a=0 := R.raw_seed _ (by omega)
  have v : g a=1 := R.raw_seed _ (by omega)
  refine ⟨f,g,hf,hg,?_⟩
  let n := a+3*d-2
  have mul : a+3*d=d*(2*d+1) := by
    rw [show 2*d+1=2*d-2+3 by omega,Nat.mul_add d _ 3]
    dsimp [a];omega
  have e : n+2=a+3*d := by unfold n;omega
  have l : a≤n := by unfold n;omega
  have diff := c.opposite (a:=a) rfl hf.1 hg.1 z (by omega)
    (by omega : a≤n+1) (by omega)
  change f (a+3*d) ≠ g (a+3*d)
  rw [← e]
  by_cases started : f (n+1)=0
  · exact c.split_gate hf.1 hg.1 l (e.trans mul) c.decisive.2.2 started (diff.mp started)
  have other : g (n+1)=0 := by
    by_cases h : g (n+1)=0
    · exact h
    exact False.elim (started (diff.mpr h))
  exact Ne.symm (c.split_gate hg.1 hf.1 l (e.trans mul) c.decisive.2.2 other started)

theorem sharp (c : UnitStep R d) (v : Nat) :
    R.PaperBound v ↔ 3*d+1 ≤ v := by
  constructor
  · intro b
    obtain ⟨f,g,h,k,diff⟩ := c.final_error
    by_cases l : 3*d+1≤v
    · exact l
    exact False.elim (diff (R.tail b h k (by omega)))
  intro l
  exact ⟨by rw [c.width];omega,fun a f g hf hg m le _ => R.tail c.upper hf hg (by omega)⟩

end UnitStep

end IMark.Driven.IntervalSteps
