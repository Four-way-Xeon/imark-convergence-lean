import IMark.Research.RayPointwiseScale

/-!
# A single repeated table decides pointwise synchronization

Starting at the repetition, read one full period of shells as a single
map G on M memory states. If any iterate is constant, G^M is constant.
A successful test gives an explicit linear bound on the endpoint of a
resetting interval. Failure leaves every later start without a reset.
-/

namespace IMark.Driven

variable {M b N i p n t : Nat} {F : Nat → Endo M}

namespace Endo

private theorem repeat_add (f : Endo M) (i j : Nat) (x : Fin M) :
    Nat.repeat f (i+j) x = Nat.repeat f j (Nat.repeat f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

private theorem constant_tail (f : Endo M)
    (flat : ∀ x y, Nat.repeat f t x = Nat.repeat f t y) (x : Fin M)
    (le : t ≤ n) : Nat.repeat f n x = Nat.repeat f t x := by
  have fixed : f (Nat.repeat f t x) = Nat.repeat f t x := by
    change Nat.repeat f (t+1) x = _
    rw [Nat.add_comm,repeat_add]
    exact flat _ _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg f (ih (by omega))).trans fixed

private theorem at_limit (f : Endo M) (flat : ∀ x y, Nat.repeat f t x = Nat.repeat f t y)
    (x : Fin M) : Nat.repeat f M x = Nat.repeat f t x := by
  obtain ⟨i,j,lt,hi,eq⟩ := Gaps.collision (fun k => Nat.repeat f k x)
  let p := j-i
  have pos : 0 < p := by unfold p;omega
  have loop (k : Nat) : Nat.repeat f (i+k*p) x = Nat.repeat f i x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,repeat_add,ih,← repeat_add,
        show i+p=j by unfold p;omega]
      exact eq.symm
  have step : Nat.repeat f (M+t*p) x = Nat.repeat f M x := by
    conv => lhs;rw [show M+t*p=i+t*p+(M-i) by omega,repeat_add,loop,← repeat_add,
      Nat.add_sub_of_le (by omega : i ≤ M)]
  have hs := Nat.le_mul_of_pos_right t pos
  exact step.symm.trans (constant_tail f flat x (by omega))

theorem constant_by_size (f : Endo M)
    (flat : ∀ x y, Nat.repeat f t x = Nat.repeat f t y) :
    ∀ x y, Nat.repeat f M x = Nat.repeat f M y := by
  intro x y
  rw [at_limit f flat x,at_limit f flat y,flat]

end Endo

namespace Driver

variable (T : Driver b N M)

/-- A short certificate only needs two equal tables and the effect of
one period. The caller must verify that the period is positive. -/
def pointAt (i p : Nat) := same (Vector.ofFn (Nat.repeat (T.segment i p) M))

theorem pointAt_iff (loop : T.table (i+p)=T.table i) :
    T.pointAt i p = true ↔ ∀ x y, T.segment i (M*p) x = T.segment i (M*p) y := by
  rw [pointAt,same_iff,T.periods loop M]
  simp only [Vector.getElem_ofFn]

private theorem reset_span (hb : 1 < b) (read : T.Reads hb F)
    (hp : 0 < p) (loop : T.table (i+p)=T.table i)
    (start : ∃ t, Reset F (b^i) t) : T.pointAt i p = true := by
  obtain ⟨t,reset⟩ := start
  let k := b^i+t
  have grow := Nat.le_mul_of_pos_right k hp
  have big := Nat.lt_pow_self (n := i+k*p) hb
  have all : Reset F (b^i) (b^(i+k*p)-b^i) :=
    reset_inside reset (Nat.le_refl _) (by unfold k at *;omega)
  unfold Reset at all
  rw [← T.segment_sound hb read,T.periods loop] at all
  rw [T.pointAt_iff loop,T.periods loop]
  exact Endo.constant_by_size _ all

private theorem next_shell (hb : 1 < b) (hp : 0 < p) (hn : 0 < n) (i : Nat) :
    ∃ t, n ≤ b^(i+t*p) ∧ b^(i+t*p) ≤ b^(max i p)*n := by
  suffices aux : ∀ k, n ≤ b^(i+k*p) →
      ∃ t, n ≤ b^(i+t*p) ∧ b^(i+t*p) ≤ b^(max i p)*n by
    have := Nat.le_mul_of_pos_right n hp
    have := Nat.lt_pow_self (n := i+n*p) hb
    exact aux n (by omega)
  intro k
  induction k with
  | zero =>
    intro high
    refine ⟨0,high,?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      (Nat.le_mul_of_pos_right _ hn)
  | succ k ih =>
    intro high
    by_cases low : n ≤ b^(i+k*p)
    · exact ih low
    refine ⟨k+1,high,?_⟩
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)) (by omega)

/-- If the test passes, every start n resets by the endpoint
b^(max(i,p)+M*p)*n. -/
theorem point_linear (hb : 1 < b) (read : T.Reads hb F)
    (hp : 0 < p) (loop : T.table (i+p)=T.table i)
    (yes : T.pointAt i p = true) (hn : 0 < n) :
    Reset F n (b^(max i p+M*p)*n-n) := by
  obtain ⟨k,low,high⟩ := next_shell hb hp hn i
  have eq := T.segment_eq (T.loop loop k) (M*p)
  have flat := (T.pointAt_iff loop).mp yes
  rw [← eq,T.segment_sound hb read] at flat
  have bound : b^(i+k*p+M*p) ≤ b^(max i p+M*p)*n := by
    rw [Nat.pow_add,Nat.pow_add _ (max i p),Nat.mul_right_comm _ _ n]
    exact Nat.mul_le_mul_right _ high
  have up := Nat.pow_le_pow_right (show 0 < b by omega) (show i+k*p ≤ i+k*p+M*p by omega)
  exact reset_inside (show Reset F (b^(i+k*p)) (b^(i+k*p+M*p)-b^(i+k*p)) from flat)
    low (by omega)

theorem point_decides (hb : 1 < b) (read : T.Reads hb F)
    (hp : 0 < p) (loop : T.table (i+p)=T.table i) :
    T.pointAt i p = true ↔ Settles F :=
  ⟨fun yes _ hn => ⟨_,T.point_linear hb read hp loop yes hn⟩,
   fun all => T.reset_span hb read hp loop (all _ (Nat.pow_pos (by omega)))⟩

theorem point_fails (hb : 1 < b) (read : T.Reads hb F)
    (hp : 0 < p) (loop : T.table (i+p)=T.table i)
    (no : T.pointAt i p = false) (late : b^i ≤ n) :
    ∀ t, ¬ Reset F n t := by
  apply later_never (n := b^i) _ late
  intro t r
  have := T.reset_span hb read hp loop ⟨t,r⟩
  simp [no] at this

end Driver
end IMark.Driven
