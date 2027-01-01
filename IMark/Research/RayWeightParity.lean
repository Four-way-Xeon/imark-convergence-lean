import IMark.Research.RayWeightAutomatic
import IMark.Research.RankWeightRamps

/-!
# The parity of projection weights and the last centre

If L is the last centre, a sufficiently late break at which weight
and index have equal parity must lie on the single ray 3^j L.
Every short relative interval eventually contains two breaks, so
the opposite parity recurs at every relative scale. Yet the exact
runs after 3^j L also give arbitrarily long intervals with equal
parity. These two properties exclude automaticity in every base.
-/

namespace IMark.Long.OffsetGrid.WeightParity

open Rank Complexity LastCenter

variable {u v L n b d x y j T : Nat} {f : Nat → Nat}

def Mismatch (u v x : Nat) := weight u v (5*x)%2 ≠ x%2

private theorem power_mod (j : Nat) : 3^j%4 = if j%2=0 then 1 else 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

private theorem one_ray (h : LastCenter u v L) (g : Star u v) :
    ∃ N, ∀ n, N ≤ n → Drop u v n → weight u v n%2 = n%2 → ∃ j, n=3^j*L := by
  obtain ⟨N,root⟩ := h.eventually_last g
  refine ⟨N,?_⟩
  intro n hn drop same
  obtain ⟨i,j,m,t,o⟩ := exists_optimal g drop.1
  have le := root n hn drop.1 i j m t o
  subst m
  have e := o.position
  have cost := o.cost
  have zero : t=0 := by
    cases t with
    | zero => rfl
    | succ t =>
      have up := factor_cost g.pos.1 g.pos.2 (by unfold Star at g; omega) h.zero
        (Factor.one.two.pow i) (n := n-5) (t := t) (k := j) (by
          simp only [Nat.mul_one]
          omega)
      simp only [Nat.mul_one] at up
      have := drop.2
      omega
  subst t
  cases i with
  | zero => exact ⟨j,by simpa using e.symm⟩
  | succ i =>
    have div : 2 ∣ 2^(i+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have even := Nat.dvd_mul_right_of_dvd div (3^j*L)
    have p := power_mod j
    have dy : 2 ∣ 3^j+1 := by split at p <;> omega
    have four : 4 ∣ 2^(i+1)*(3^j+1) := Nat.mul_dvd_mul div dy
    omega

private theorem two_points {a c x y : Nat} (far : x < y) (near : y < 3*x)
    (left : x=3^a*L) (right : y=3^c*L) : False := by
  rcases Nat.lt_or_ge a c with lt|ge
  · have high := Nat.mul_le_mul_right L
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show a+1 ≤ c by omega))
    rw [Nat.pow_succ',Nat.mul_assoc] at high
    omega
  have low := Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide : 0 < 3) ge)
  omega

/-- The short initial part of the suffix interval suffices. This
allows the same argument to read either heap indices or indices on
the progression of multiples of five. -/
theorem populated (h : LastCenter u v L) (g : Star u v) (hx : 0 < x) :
    ∃ B, ∀ T, B ≤ T → ∃ i, 5*i < T ∧ Mismatch u v (T*x+i) := by
  obtain ⟨A,ray⟩ := one_ray h g
  obtain ⟨N,bound⟩ := relative g (200*(x+1))
  refine ⟨A+N+40,?_⟩
  intro T large
  let t := T/20
  have lo := Nat.le_mul_of_pos_right T hx
  have pay := Nat.mul_le_mul_right (x+1) (show T ≤ 40*t by unfold t; omega)
  rw [Nat.mul_succ T x,Nat.mul_assoc 40 t] at pay
  have len : 40 ≤ T ∧ 20*t ≤ T := by unfold t; omega
  have one (m : Nat) (l : 5*(T*x) ≤ m) (r : m ≤ 5*(T*x+t)) (d : 5 ∣ m) :
      ∃ y, m < y ∧ y ≤ m+5*t ∧ Drop u v y := by
    apply Classical.byContradiction
    intro no
    have run := (run_iff (t := t) g d).mpr (fun y a b dy => no ⟨y,a,b,dy⟩)
    have lim := bound m t (by omega) d run
    rw [Nat.mul_right_comm 200 (x+1),Nat.mul_assoc 200 t] at lim
    omega
  obtain ⟨y,ly,ry,dy⟩ := one (5*(T*x)) (by omega) (by omega) (by omega)
  obtain ⟨z,lz,rz,dz⟩ := one (5*(T*x+t)) (by omega) (by omega) (by omega)
  apply Classical.byContradiction
  intro no
  have stable (n : Nat) (l : 5*(T*x) ≤ n) (r : n ≤ 5*(T*x+2*t)) (drop : Drop u v n) :
      ∃ j, n=3^j*L := by
    apply ray n (by omega) drop
    have dv := drop.1
    have eq : ¬ Mismatch u v (T*x+(n/5-T*x)) := fun e =>
      no ⟨n/5-T*x,by omega,e⟩
    unfold Mismatch at eq
    rw [show T*x+(n/5-T*x)=n/5 by omega,Nat.mul_div_cancel' dv] at eq
    omega
  obtain ⟨a,ea⟩ := stable y (by omega) (by omega) dy
  obtain ⟨c,ec⟩ := stable z (by omega) (by omega) dz
  exact two_points (by omega) (by omega) ea ec

/-- Choose j and L of the same parity. The value at 3^j L has
that parity, and subsequent unit growth preserves the agreement. -/
theorem gaps (h : LastCenter u v L) (g : Star u v) (t : Nat) :
    ∃ m, ∀ i, i ≤ t → ¬ Mismatch u v (m+i) := by
  let j := 2*t*(t+L)+L
  have parity : j%2=L%2 := by unfold j; rw [Nat.mul_assoc]; omega
  have big : 2*t*(t+L) ≤ 3^j :=
    Nat.le_trans (show 2*t*(t+L) ≤ j by unfold j; omega)
      (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  obtain ⟨m,em⟩ := Nat.dvd_mul_left_of_dvd h.dvd (3^j)
  have p := power_mod j
  have same : m%2=L%2 := by
    have odd : 3^j%2=1 := by split at p <;> omega
    have e := congrArg (· % 2) em
    rw [Nat.mul_mod (3^j) L,odd,Nat.one_mul,Nat.mod_mod] at e
    omega
  refine ⟨m,?_⟩
  intro i hi
  have len := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hi)
    (Nat.add_le_add_right hi L)) big
  have run := ramp g h.size h.dvd h.zero h.last len
  rw [em,show 5*m+i*5=5*(m+i) by omega] at run
  unfold Mismatch
  split at p <;> omega

private def key (machine : DigitMachine b N f) (d x : Nat) :=
  x%2+2*(machine.state (d*x)).val

private theorem copy (machine : DigitMachine b N f) (hb : 1 < b)
    (hd : 0 < d) (small : d ≤ 5) (read : ∀ m, f (d*m)%2 = weight u v (5*m)%2)
    (hx : 0 < x) (hy : 0 < y) (equal : key machine d x = key machine d y)
    {i : Nat} (short : 5*i < b^j) :
    Mismatch u v (b^j*x+i) ↔ Mismatch u v (b^j*y+i) := by
  unfold key at equal
  have same : machine.state (d*x) = machine.state (d*y) := Fin.ext (by omega)
  have len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right i small) short
  have out := machine.aligned_blocks hb (Nat.mul_pos hd hx) (Nat.mul_pos hd hy) same len
  have parity : (b^j*x+i)%2 = (b^j*y+i)%2 := by
    rw [Nat.add_mod,Nat.mul_mod,show x%2=y%2 by omega,← Nat.mul_mod,← Nat.add_mod]
  unfold Mismatch
  rw [← read,← read,Nat.mul_add d (b^j*x),Nat.mul_add d (b^j*y),
      Nat.mul_left_comm d (b^j) x,Nat.mul_left_comm d (b^j) y,out,parity]

private theorem uniform (h : LastCenter u v L) (g : Star u v)
    (machine : DigitMachine b N f) (hb : 1 < b) (hd : 0 < d) (small : d ≤ 5)
    (read : ∀ m, f (d*m)%2 = weight u v (5*m)%2) (q : Nat) :
    ∃ J, ∀ j, J ≤ j → ∀ x, 0 < x → key machine d x < q →
      ∃ i, 5*i < b^j ∧ Mismatch u v (b^j*x+i) := by
  induction q with
  | zero => exact ⟨0,by intro j hj x hx e; omega⟩
  | succ q ih =>
    obtain ⟨J,old⟩ := ih
    by_cases seen : ∃ y, 0 < y ∧ key machine d y = q
    · obtain ⟨y,hy,eq⟩ := seen
      obtain ⟨K,good⟩ := populated h g hy
      refine ⟨J+K,?_⟩
      intro j high x hx le
      by_cases low : key machine d x < q
      · exact old j (by omega) x hx low
      obtain ⟨i,hi,hit⟩ := good (b^j) (Nat.le_of_lt
        (Nat.lt_of_le_of_lt (by omega : K ≤ j) (Nat.lt_pow_self hb)))
      exact ⟨i,hi,(copy machine hb hd small read hx hy (by omega) hi).mpr hit⟩
    refine ⟨J,?_⟩
    intro j high x hx le
    exact old j high x hx (Nat.lt_of_le_of_ne (by omega) (fun e => seen ⟨x,hx,e⟩))

/-- The output can be numerical. Only its parity on the tested
progression matters, and other outputs are left unrestricted. -/
theorem not_automatic (h : LastCenter u v L) (g : Star u v)
    (hb : 1 < b) (hd : 0 < d) (small : d ≤ 5)
    (read : ∀ m, f (d*m)%2 = weight u v (5*m)%2) : ¬ Automatic b f := by
  rintro ⟨N,⟨machine⟩⟩
  obtain ⟨J,good⟩ := uniform h g machine hb hd small read (2*N)
  obtain ⟨m,quiet⟩ := gaps h g (2*b^J)
  let x := m/b^J+1
  have pos : 0 < b^J := Nat.pow_pos (by omega)
  have left : m < b^J*x := Nat.lt_mul_div_succ m pos
  have right : b^J*x ≤ m+b^J := by
    unfold x
    rw [Nat.mul_succ]
    have := Nat.mul_div_le m (b^J)
    omega
  have state : key machine d x < 2*N := by
    have := (machine.state (d*x)).isLt
    unfold key
    omega
  obtain ⟨i,hi,hit⟩ := good J (Nat.le_refl _) x (Nat.succ_pos _) state
  apply quiet (b^J*x+i-m) (by omega)
  rwa [Nat.add_sub_of_le (by omega : m ≤ b^J*x+i)]

theorem column (h : LastCenter u v L) (g : Star u v) (hb : 1 < b) :
    ¬ Automatic b (fun m => weight u v (5*m)%2) :=
  not_automatic h g hb (by decide : 0 < 1) (by decide) (by intro m; simp)

theorem all_heaps (h : LastCenter u v L) (g : Star u v) (hb : 1 < b) :
    ¬ Automatic b (fun m => weight u v m%2) :=
  not_automatic h g hb (by decide : 0 < 5) (by decide) (by intro m; simp)

theorem pointwise_of_automatic (g : Star u v) (hb : 1 < b)
    (aut : Automatic b (fun m => weight u v (5*m)%2)) : Pointwise u v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨L,h⟩ := (lastCenter_iff g).mpr no
  exact column h g hb aut

end IMark.Long.OffsetGrid.WeightParity
