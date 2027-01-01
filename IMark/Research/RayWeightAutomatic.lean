import IMark.Research.RayWeightBreaks
import IMark.Research.ComplexityAutomatic

/-!
# Breaks of unit growth and automata

In both games every run of unit growth has length o(n) relative
to its start n. Thus any fixed positive base-b prefix has a break
among its extensions of every sufficiently large length. If an
automaton recognized those breaks, finitely many states would give
a common suffix length, hence bounded gaps. This is impossible on
the finite-centre branch.
-/

namespace IMark.Long.OffsetGrid.LastCenter

open Rank Complexity

variable {u v L n t k b N x : Nat} {f : Nat → Nat}

theorem run_iff (g : Star u v) (hd : 5 ∣ n) :
    Run u v n t ↔ ∀ x, n < x → x ≤ n+5*t → ¬Drop u v x := by
  constructor
  · intro r x lo up d
    obtain ⟨dx,small⟩ := d
    let i := (x-n)/5
    have p := r i (by unfold i; omega)
    have q := r (i-1) (by unfold i; omega)
    rw [show n+5*i = x by unfold i; omega] at p
    rw [show n+5*(i-1) = x-5 by unfold i; omega] at q
    omega
  intro clean a ha
  induction a with
  | zero => simp
  | succ a ih =>
    have e := ih (by omega)
    have up := increase g (n := n+5*a) (Or.inl (by omega)) 1
    have lower := clean (n+5*(a+1)) (by omega) (by omega)
    unfold Drop at lower
    rw [show n+5*(a+1)-5=n+5*a by omega] at lower
    rw [show n+5*a+1*5=n+5*(a+1) by omega] at up
    omega

private theorem relative_last (h : LastCenter u v L) (g : Star u v) (k : Nat) :
    ∃ N, ∀ n t, N ≤ n → 5 ∣ n → Run u v n t → k*t ≤ n := by
  obtain ⟨N,est⟩ := last_slope g h.size h.dvd h.zero h.last (k+1)
  refine ⟨N,?_⟩
  intro n t hn hd r
  have lo := Nat.mul_le_mul_left (k+1) (est n hn hd).1
  rw [Nat.mul_comm (2*weight u v n+1) L,← Nat.mul_assoc] at lo
  have hi := (est (n+5*t) (by omega) (by omega)).2
  rw [r t (Nat.le_refl _),Nat.mul_add 2,
    show 2*weight u v n+2*t+2 = (2*weight u v n+1)+(2*t+1) by omega,
    Nat.mul_add ((k+1)*L),Nat.mul_succ ((k+1)*L) (2*t),Nat.mul_left_comm ((k+1)*L) 2 t,
    Nat.mul_add (k+1+1),Nat.succ_mul (k+1) n,Nat.mul_left_comm (k+1+1) 5,
    Nat.succ_mul (k+1) t] at hi
  have high := Nat.mul_le_mul_right t (Nat.mul_le_mul_left (k+1) h.size)
  rw [Nat.mul_comm (k+1) 5,Nat.mul_assoc 5] at high
  rw [Nat.succ_mul k t] at high hi
  omega

/-- Every sufficiently late run is short relative to its start.
This estimate holds on both sides of the convergence dichotomy. -/
theorem relative (g : Star u v) (k : Nat) :
    ∃ N, ∀ n t, N ≤ n → 5 ∣ n → Run u v n t → k*t ≤ n := by
  by_cases p : Pointwise u v
  · obtain ⟨N,bound⟩ := (pointwise_iff_sublinear g).mp p (k+5)
    refine ⟨N,?_⟩
    intro n t high _ r
    have h := bound (n+5*t) (by omega)
    rw [r t (Nat.le_refl _),Nat.mul_add,Nat.add_mul k 5 t] at h
    omega
  obtain ⟨L,h⟩ := (lastCenter_iff g).mpr p
  exact h.relative_last g k

/-- Every fixed positive prefix has at least one marked extension
of each sufficiently large length. -/
theorem populated (g : Star u v) (hb : 1 < b) (hx : 0 < x) :
    ∃ J, ∀ j, J ≤ j → ∃ i, i < b^j ∧ Drop u v (b^j*x+i) := by
  obtain ⟨N,bound⟩ := relative g (20*(x+1))
  refine ⟨N+20,?_⟩
  intro j late
  let a := b^j
  let n := a*x+(5-(a*x)%5)%5
  have big : N+20 ≤ a := Nat.le_trans late (Nat.le_of_lt (Nat.lt_pow_self hb))
  have lo := Nat.le_mul_of_pos_right a hx
  have near : a*x ≤ n ∧ n ≤ a*x+4 := by unfold n; omega
  have hd : 5 ∣ n := by unfold n; omega
  apply Classical.byContradiction
  intro no
  have r : Run u v n (a/10) := by
    apply (run_iff g hd).mpr
    intro y l h d
    exact no ⟨y-a*x,by change y-a*x < a; omega,
      by rw [show b^j*x+(y-a*x)=y by change a*x+(y-a*x)=y; omega]; exact d⟩
  have high := bound n _ (by omega) hd r
  rw [Nat.mul_right_comm 20 (x+1)] at high
  have grow := Nat.mul_le_mul_right (x+1) (show a ≤ 20*(a/10) by omega)
  rw [Nat.mul_succ a x] at grow
  omega

private theorem all_states (g : Star u v) (hb : 1 < b)
    (machine : DigitMachine b N f) (read : ∀ n, Drop u v n ↔ f n = 0) (q : Nat) :
    ∃ J, ∀ j, J ≤ j → ∀ x, 0 < x → (machine.state x).val < q →
      ∃ i, i < b^j ∧ Drop u v (b^j*x+i) := by
  induction q with
  | zero => exact ⟨0,by intro j hj x hx e; omega⟩
  | succ q ih =>
    obtain ⟨J,old⟩ := ih
    by_cases seen : ∃ y, 0 < y ∧ (machine.state y).val = q
    · obtain ⟨y,hy,eq⟩ := seen
      obtain ⟨K,good⟩ := populated g hb hy
      refine ⟨J+K,?_⟩
      intro j high x hx le
      by_cases small : (machine.state x).val < q
      · exact old j (by omega) x hx small
      have same : machine.state x = machine.state y := Fin.ext (by omega)
      obtain ⟨i,hi,d⟩ := good j (by omega)
      exact ⟨i,hi,by rw [read,machine.aligned_blocks hb hx hy same hi]; exact (read _).mp d⟩
    refine ⟨J,?_⟩
    intro j high x hx le
    exact old j high x hx (Nat.lt_of_le_of_ne (by omega) (fun e => seen ⟨x,hx,e⟩))

theorem automatic_gaps (g : Star u v) (hb : 1 < b) (a : Automatic b f)
    (read : ∀ n, Drop u v n ↔ f n = 0) :
    ∃ W, ∀ n, ∃ x, n < x ∧ x ≤ n+W ∧ Drop u v x := by
  obtain ⟨N,⟨machine⟩⟩ := a
  obtain ⟨J,good⟩ := all_states g hb machine read N
  refine ⟨2*b^J,?_⟩
  intro n
  let x := n/b^J+1
  have lo : n < b^J*x := Nat.lt_mul_div_succ n (Nat.pow_pos (by omega))
  have hi : b^J*x ≤ n+b^J := by
    unfold x
    rw [Nat.mul_succ]
    have := Nat.mul_div_le n (b^J)
    omega
  obtain ⟨i,lim,d⟩ := good J (Nat.le_refl _) x (Nat.succ_pos _) (machine.state x).isLt
  exact ⟨_,by omega,by omega,d⟩

private theorem quadratic (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 3
    · subst k; decide
    have bound := ih (by omega)
    have lower := Nat.mul_le_mul_right k (by omega : 4 ≤ k)
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    omega

/-- Even arbitrarily far out, runs can be arbitrarily long in the
case of a last zero. This is compatible with their sublinear length. -/
theorem arbitrarily_long (h : LastCenter u v L) (g : Star u v) (t A : Nat) :
    ∃ n, A ≤ n ∧ 5 ∣ n ∧ Run u v n t := by
  obtain ⟨N,all⟩ := h.long_run g
  let k := N+A+5*t+6
  have cap := quadratic (by unfold k; omega : 4 ≤ k)
  have lower := Nat.mul_le_mul_right k (show 5*t+2 ≤ k by unfold k; omega)
  rw [Nat.add_mul (5*t) 2] at lower
  have room : 5*t*(k+1)+5 ≤ 2^k := by
    rw [Nat.mul_succ]
    have : 5*t+6 ≤ k := by unfold k; omega
    omega
  have hi : N+A ≤ 2^k := Nat.le_trans (show N+A ≤ k by unfold k; omega)
    (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  obtain ⟨n,lo,_,d,r⟩ := all (2^k) k t (by omega) (Nat.le_refl _) room
  exact ⟨n,by omega,d,r⟩

/-- Automatic recognition of the breaks would imply pointwise
convergence. The base may be any integer greater than one. -/
theorem pointwise_of_automatic (g : Star u v) (hb : 1 < b) (a : Automatic b f)
    (read : ∀ n, Drop u v n ↔ f n = 0) : Pointwise u v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨L,h⟩ := (lastCenter_iff g).mpr no
  obtain ⟨W,all⟩ := automatic_gaps g hb a read
  obtain ⟨n,_,hd,r⟩ := h.arbitrarily_long g W 0
  obtain ⟨m,lo,hi,d⟩ := all n
  exact (run_iff g hd).mp r m lo (by omega) d

theorem not_automatic (h : LastCenter u v L) (g : Star u v) (hb : 1 < b)
    (read : ∀ n, Drop u v n ↔ f n = 0) : ¬ Automatic b f :=
  fun a => (lastCenter_iff g).mp ⟨L,h⟩ (pointwise_of_automatic g hb a read)

end IMark.Long.OffsetGrid.LastCenter
