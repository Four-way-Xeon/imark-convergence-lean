import IMark.Research.IntervalDeadline

/-!
# Complete synchronization classification with a single divisor

For S = {1,...,t−1}, t ≥ 3, and one divisor d, pointwise
synchronization is equivalent to d ≡ 1 (mod t). There is never
a uniform bound. In the convergent case, legal all-one guesses
give a sequence of errors at offsets growing linearly in the start.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d i n m j g k a b u : Nat} {f : Nat → Nat}

def ones (R : Rules) (a : Nat) := R.raw a fun _ => 1

theorem legal (ha : R.w≤a) : R.Legal a (ones R a) := by
  refine ⟨R.raw_follows a _,?_⟩
  intro n l r
  have := List.length_pos_of_mem R.largest
  rw [ones,R.raw_seed _ r,R.all_moves (by omega),List.length_append,List.length_map]
  omega

theorem displaced (c : Clock R t d)
    (base : a=start t d i+2) (late : R.w≤a)
    (lo : a+R.w ≤ n) (hi : n<alpha d i)
    (ph : (n-start t d i)%t=1) : ones R a n=0 ∧ R.value n=1 := by
  have ht := c.size
  have hw := c.width
  have layer : Layer R (ones R a) a (a+R.w) 0 :=
    ⟨(legal late).1,Nat.le_refl _,fun _ _ _ e => False.elim (by omega)⟩
  refine ⟨?_,((c.pattern i).left n (by omega) hi).trans ph⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have safe : 0 ∉ R.inputs n := by
      intro h
      rcases c.left_input (c.before i) (by omega) hi h with z|z
      · omega
      rw [ph,Nat.mod_eq_of_lt (by omega)] at z;omega
    by_cases first : n=a+R.w
    · rw [layer.run n lo,mex_eq_zero_iff]
      intro bad
      rcases List.mem_append.mp bad with l|r
      · obtain ⟨s,hs,v⟩ := List.mem_map.mp l
        have := R.steps_le s hs
        rw [ones,R.raw_seed _ (by omega)] at v
        contradiction
      exact safe r
    have left : (a+R.w-start t d i)%t=1 := by
      rw [show a+R.w-start t d i=1+t by omega,Nat.add_mod_right,Nat.mod_eq_of_lt c.gt]
    have prev : a+R.w≤n-t := by
      by_cases e : n<a+R.w+t
      · exact False.elim (phase_ne (by omega : a+R.w-start t d i<n-start t d i) (by omega)
          (left.trans ph.symm))
      omega
    have pv : (n-t-start t d i)%t=1 := by
      rw [← Nat.add_mod_right,show n-t-start t d i+t=n-start t d i by omega,ph]
    exact c.advance layer prev (ih _ (by omega) prev (by omega) pv) (by omega)
      (Nat.zero_le _) safe

/-- A legal witness at an explicit offset for every positive generation. -/
theorem witnesses (c : Clock R t d) (i : Nat) :
    let a := start t d (i+1)+2
    let q := d^(i+1)*(d+1-t)
    let n := alpha d (i+1)-t
    R.Legal a (ones R a) ∧ ones R a n=0 ∧ R.value n=1 ∧
      n+t+3=a+q ∧ 2*(a-1) ≤ (t+1)*q := by
  dsimp only
  have ht := c.size
  have hd := c.large
  have hw := c.width
  have length := left_length t d i (by omega)
  have st := c.start_bound 0 i
  rw [show 0+1+i=i+1 by omega,show start t d 1=d*t+1 by rfl] at st
  have st' : start t d (i+1)+1 ≤ d^(i+1)*(t+1) := by
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_add d t 1,Nat.mul_one]
    exact Nat.le_trans st (Nat.mul_le_mul_left _ (by omega))
  have lower : d ≤ start t d (i+1) := by
    rw [start]
    have := c.widthB i
    have := c.lower i
    omega
  have l := Nat.mul_le_mul (Nat.le_self_pow (by omega : i+1≠0) d) (by omega : 2≤d+1-t)
  have ph := c.left_last (i+1) (by decide : 0<1) c.gt
  rw [show alpha d (i+1)+1-(t+1)=alpha d (i+1)-t by omega] at ph
  have late : R.w ≤ start t d (i+1)+2 := by omega
  obtain ⟨z,g⟩ := c.displaced rfl late (by omega) (by omega) ph
  refine ⟨legal late,z,g,by omega,?_⟩
  rw [show start t d (i+1)+2-1=start t d (i+1)+1 by omega]
  have bound := Nat.mul_le_mul_left 2 st'
  apply Nat.le_trans bound
  have low := Nat.mul_le_mul_left (d^(i+1)) (by omega : 2≤d+1-t)
  have p := Nat.mul_le_mul_left (t+1) low
  rw [Nat.mul_comm _ 2,Nat.mul_left_comm (t+1),Nat.mul_comm (t+1) (d^(i+1))] at p
  exact p

theorem unbounded (c : Clock R t d) (v : Nat) : ¬ R.PaperBound v := by
  intro h
  let i := v+t+3
  have ht := c.size
  have hd := c.large
  have grow : i+1<d^(i+1) := Nat.lt_pow_self (by omega)
  have mul := Nat.le_mul_of_pos_right (d^(i+1)) (by omega : 0<d+1-t)
  obtain ⟨ok,z,g,eq,_⟩ := c.witnesses i
  have bad := R.tail h ok (R.true_legal _) (by unfold i at *;omega :
    start t d (i+1)+2+v≤alpha d (i+1)-t)
  omega

/-- Classification with no assumptions on the divisor beyond the rules. -/
theorem classification (h : Interval R t) (ht : 3≤t) (hd : R.D=[d]) :
    (R.Pointwise ↔ d%t=1) ∧ (∀ v, ¬ R.PaperBound v) := by
  by_cases eq : d%t=1
  · have c : Clock R t d := ⟨h,ht,hd,eq⟩
    exact ⟨⟨fun _ => eq,fun _ => c.pointwise⟩,c.unbounded⟩
  have no := one h ht hd eq
  refine ⟨iff_of_false no eq,?_⟩
  intro v yes
  exact no (fun a _ _ f g => ⟨a+v,fun _ => R.tail yes f g⟩)

end IMark.Driven.IntervalSteps.Clock
