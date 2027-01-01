import IMark.Research.WaitSyncEval

/-!
# A linear cutoff for every individual finite waiting time

If two memories agree after any number of iterations of a function on
M elements, they already agree after M-1 iterations. Apply this fact
to one period of the scale tables. It bounds every finite wait, even
in games having an infinite wait at some other start.
-/

namespace IMark.Driven.Joint.Limit

variable {M N b i p n t : Nat} {F : Nat → Endo M} {x y : Fin M}

private theorem repeat_add (f : Endo M) (i j : Nat) (x : Fin M) :
    Nat.repeat f (i+j) x = Nat.repeat f j (Nat.repeat f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

private theorem on_cycle (f : Endo M) (x : Fin M) :
    ∃ p, 0 < p ∧ ∀ j, Nat.repeat f (M-1+j*p) x = Nat.repeat f (M-1) x := by
  obtain ⟨i,k,lt,hi,eq⟩ := Gaps.collision (fun m => Nat.repeat f m x)
  let p := k-i
  have loop (j : Nat) : Nat.repeat f (i+j*p) x = Nat.repeat f i x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,repeat_add,ih,← repeat_add,
        show i+p=k by unfold p;omega]
      exact eq.symm
  refine ⟨p,by unfold p;omega,?_⟩
  intro j
  conv =>
    lhs
    rw [show M-1+j*p=i+j*p+(M-1-i) by omega,repeat_add,loop,← repeat_add,
      Nat.add_sub_of_le (by omega : i ≤ M-1)]

/-- Initial memories may be arbitrary. No other pair has to meet. -/
theorem pair_by_size {f : Endo M} (hit : Nat.repeat f t x = Nat.repeat f t y) :
    Nat.repeat f (M-1) x = Nat.repeat f (M-1) y := by
  obtain ⟨p,hp,xp⟩ := on_cycle f x
  obtain ⟨q,hq,yq⟩ := on_cycle f y
  have a := xp (t*q)
  rw [Nat.mul_right_comm t q p] at a
  have large : t ≤ M-1+t*p*q := by
    have := Nat.le_mul_of_pos_right t hp
    have := Nat.le_mul_of_pos_right (t*p) hq
    omega
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le large
  rw [← a,← yq (t*p),e,repeat_add,repeat_add,hit]

private theorem persist {l : Nat} (eq : steps F n t x = steps F n t y) (le : t ≤ l) :
    steps F n l x = steps F n l y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [steps_add,steps_add,eq]

private theorem next_scale (hb : 1 < b) (hn : 0 < n) (hp : 0 < p) (i : Nat) :
    ∃ j, n ≤ b^(i+j*p) ∧ b^(i+j*p) ≤ b^(max i p)*n := by
  have some_scale : ∃ j, n ≤ b^(i+j*p) := by
    have := Nat.le_mul_of_pos_right n hp
    have := Nat.lt_pow_self (n := i+n*p) hb
    exact ⟨n,by omega⟩
  obtain ⟨j,ok,minimal⟩ := least some_scale
  refine ⟨j,ok,?_⟩
  cases j with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      (Nat.le_mul_of_pos_right _ hn)
  | succ j =>
    have prev : b^(i+j*p) < n := by
      exact Nat.lt_of_not_ge (fun big => Nat.not_succ_le_self j (minimal j big))
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      (Nat.le_of_lt prev)

/-- A verified table loop gives a bound for a single merging pair.
The start scale and period may be supplied independently. -/
theorem pair_limit (T : Driver b N M) (hb : 1 < b) (read : T.Reads hb F)
    (hp : 0 < p) (loop : T.table (i+p) = T.table i) (hn : 0 < n)
    (hit : steps F n t x = steps F n t y) :
    steps F n (b^(max i p+(M-1)*p)*n-n) x =
      steps F n (b^(max i p+(M-1)*p)*n-n) y := by
  obtain ⟨j,low,high⟩ := next_scale hb hn hp i
  let start := i+j*p
  let s := b^start
  change n ≤ s at low
  change s ≤ b^(max i p)*n at high
  have same : T.table start = T.table i := T.loop loop j
  have segment (r : Nat) (z : Fin M) :
      steps F n (b^(start+r*p)-n) z =
        Nat.repeat (T.segment i p) r (steps F n (s-n) z) := by
    have e := T.segment_sound hb read start (r*p)
    rw [T.segment_eq same,T.periods loop] at e
    have up : s ≤ b^(start+r*p) := Nat.pow_le_pow_right (by omega) (by omega : start ≤ start+r*p)
    rw [e]
    change steps F n _ z = steps F s (b^(start+r*p)-s) (steps F n (s-n) z)
    rw [show b^(start+r*p)-n=(s-n)+(b^(start+r*p)-s) by omega,steps_add,
      Nat.add_sub_of_le low]
  have big : t ≤ b^(start+t*p)-n := by
    have wide : t+1 ≤ b^(t*p) := by
      have := Nat.le_mul_of_pos_right t hp
      have := Nat.lt_pow_self (n := t*p) hb
      omega
    have prod := Nat.mul_le_mul_left s wide
    rw [Nat.mul_succ] at prod
    have := Nat.le_mul_of_pos_left t (show 0 < s by omega)
    rw [Nat.pow_add]
    change t ≤ s*b^(t*p)-n
    omega
  have h := persist hit big
  rw [segment t x,segment t y] at h
  have at_limit := pair_by_size h
  rw [← segment _ x,← segment _ y] at at_limit
  apply persist at_limit
  apply Nat.sub_le_sub_right
  rw [Nat.pow_add,Nat.pow_add _ (max i p),Nat.mul_right_comm _ _ n]
  exact Nat.mul_le_mul_right _ high

theorem exponent (hm : 0 < M) (k : Nat) : max k k+(M-1)*k = M*k := by
  rw [Nat.max_self,Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left k hm
  omega

end IMark.Driven.Joint.Limit

namespace IMark.Driven.Joint

variable {b N i p : Nat} (A : Source b N) (R : Rules) (hb : 1 < b)

/-- A loop certificate is sufficient to decide if a fixed start ever
synchronizes. No hypothesis on the other starts is needed. -/
theorem loop_waits_iff (read : A.Reads hb R.inputs) (hp : 0 < p)
    (loop : (A.driver R).table (i+p) = (A.driver R).table i) (a : Nat) :
    R.Waits a (b^(max i p+(R.memories-1)*p)*(a+R.w)-(a+R.w)) ↔
      ∃ c, R.Waits a c := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨c,ok⟩
  rw [waits_iff_merges,merges_iff] at ok ⊢
  have hw := R.positive
  refine ⟨?_,?_⟩
  · have big : 2 ≤ b^(max i p+(R.memories-1)*p) := Nat.one_lt_pow (by omega) hb
    have := Nat.mul_le_mul_right (a+R.w) big
    omega
  intro x y hx hy
  exact Limit.pair_limit (A.driver R) hb (A.reads_update R hb read) hp loop
    (by omega) (ok.2 x y hx hy)

/-- The automatic loop search uses the same number as start scale and
period. The exponent simplifies to the memory size times this number. -/
def deadlineFactor : Nat := b^(R.memories * (A.driver R).meeting R.memories_pos)

def ceiling (a : Nat) : Nat := deadlineFactor A R * (a+R.w) - (a+R.w)

include hb in
theorem ceiling_ge (a : Nat) : R.w ≤ ceiling A R a := by
  have pos := (A.driver R).meeting_spec R.memories_pos
  have two : 2 ≤ deadlineFactor A R :=
    Nat.one_lt_pow (Nat.ne_of_gt (Nat.mul_pos R.memories_pos pos.1)) hb
  have := Nat.mul_le_mul_right (a+R.w) two
  unfold ceiling
  omega

/-- A concrete pair of initial memories only needs to be tested once,
even if some other pair never merges. -/
theorem pair_ceiling (read : A.Reads hb R.inputs) {a t : Nat} {x y : Fin R.memories}
    (hit : steps R.update (a+R.w) t x = steps R.update (a+R.w) t y) :
    steps R.update (a+R.w) (ceiling A R a) x = steps R.update (a+R.w) (ceiling A R a) y := by
  have h := (A.driver R).meeting_spec R.memories_pos
  have hw := R.positive
  have e := Limit.pair_limit (A.driver R) hb (A.reads_update R hb read)
    h.1 h.2.2 (by omega : 0 < a+R.w) hit
  rw [Limit.exponent R.memories_pos] at e
  exact e

theorem ceiling_iff (read : A.Reads hb R.inputs) (a : Nat) :
    R.Waits a (ceiling A R a) ↔ ∃ c, R.Waits a c := by
  have h := (A.driver R).meeting_spec R.memories_pos
  have e := loop_waits_iff A R hb read h.1 h.2.2 a
  rw [Limit.exponent R.memories_pos] at e
  exact e

theorem leastWait_le_ceiling (read : A.Reads hb R.inputs) {a c : Nat}
    (h : R.LeastWait a c) : c ≤ ceiling A R a :=
  h.2 _ ((ceiling_iff A R hb read a).mpr ⟨c,h.1⟩)

end IMark.Driven.Joint
