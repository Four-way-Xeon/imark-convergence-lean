import IMark.Research.RayOneFront

/-!
# Exact delays and pointwise separation with one divisor

For d=4+3k and P=d^(i+1), i≥2, the exact convergence time from P−2
is 2P + (P−d)/(d−1) + 3. The two witnesses use only 0 and 1 in
their initial windows. At arbitrary starts there is a linear upper
bound. Thus a single exact divisor permits pointwise convergence
without a uniform bound, even with an automatic full Grundy word.
-/

namespace IMark.Driven.OneModThree

variable {k i a m : Nat} {f g : Nat → Nat}

def start (k i : Nat) := width k i - 2

theorem gap_eq (k i : Nat) : (d k-1)*gap k i+d k=width k i := by
  have hd := large k
  induction i with
  | zero => simp [gap,width]
  | succ i ih =>
    rw [gap,Nat.mul_add,Nat.add_assoc,ih,wider,Nat.mul_comm (width k i),
      ← Nat.succ_mul,show (d k-1).succ = d k by omega]

theorem time_eq (k i : Nat) :
    time k i = 2*width k i + (width k i-d k)/(d k-1) + 3 := by
  have hd := large k
  have e : width k i-d k=(d k-1)*gap k i := by have := gap_eq k i;omega
  rw [time,front,e,Nat.mul_div_cancel_left _ (by omega)]
  omega

private theorem seed_legal (k : Nat) (p : Level) (b : Bool) (j : Nat) (hj : j < 2) :
    (game k).atDigit (seed p b) j ≤ 1 := by
  have e : ∀ p : Level, ∀ b : Bool, ∀ j : Fin 2,
      (game 0).atDigit (seed p b) j.val ≤ 1 := by decide +kernel
  exact e _ _ ⟨j,hj⟩

private theorem witness (k : Nat) (hi : 2 ≤ i) (b : Bool) :
    ∃ f, (game k).Legal (start k i) f ∧
      (∀ j, j < 2 → f (start k i+j) ≤ 1) ∧
      f (start k i+time k i-1)=(if b then 2 else 3) := by
  let x := seed (level k i) b
  have width4 := width_large k i
  have start2 : 2 ≤ start k i := by unfold start;omega
  have enter : start k i+(game k).w=width k i := by
    change start k i+2=_
    unfold start;omega
  obtain ⟨f,hf,valid,matchF⟩ := (game k).realize (start k i) x
  have init (j : Nat) (hj : j < 2) : f (start k i+j) ≤ 1 := by
    rw [← matchF j hj]
    exact seed_legal k _ _ _ hj
  refine ⟨f,⟨hf,?_⟩,init,?_⟩
  · intro m low high
    change m < start k i+2 at high
    have a := init (m-start k i) (by omega)
    rw [Nat.add_sub_of_le low] at a
    rw [Rules.all_moves _ (by show 2 ≤ m;omega),List.length_append,List.length_map]
    change f m ≤ 2+_
    omega
  have run := (game k).steps_frame hf valid matchF (front k i+1)
  rw [enter] at run
  have finalState : (game k).frame (start k i+(front k i+1)+1) f =
      ((if b then 8 else 12) : Memory) := run.symm.trans (last k hi b)
  have read : (game k).Matches (start k i+(front k i+1)+1) f
      ((game k).frame (start k i+(front k i+1)+1) f) :=
    (game k).frame_matches (fun m hm => valid m (by omega))
  have tail := read 0 (by decide : 0 < 2)
  rw [finalState] at tail
  rw [show start k i+time k i-1=start k i+(front k i+1)+1+0 by unfold time;omega,
    ← tail]
  have decode : ∀ z : Bool, (game 0).atDigit ((if z then 8 else 12) : Memory) 0 =
      (if z then 2 else 3) := by decide +kernel
  exact decode b

/-- An upper bound for every earlier start, with no automaticity
assumption on the guesses. -/
theorem by_scale (hi : 2 ≤ i) (early : a+2 ≤ width k i)
    (hf : (game k).Legal a f) (hg : (game k).Legal a g)
    (late : start k i+time k i ≤ m) : f m=g m := by
  have hw : (game k).w=2 := rfl
  have width4 := width_large k i
  have eq : a+(game k).w+(start k i-a+time k i)=width k i+time k i := by
    rw [hw];unfold start;omega
  have reset : Reset (game k).update (width k i) (time k i) :=
    fun x y => (complete k hi x).trans (complete k hi y).symm
  apply (game k).agreement hf hg
    (reset_inside (t := start k i-a+time k i) reset (by rw [hw];omega) (by rw [eq]; exact Nat.le_refl _))
  rw [hw]
  have : 2 ≤ time k i := by unfold time;omega
  unfold start at *
  omega

/-- The bound is attained by two binary seed windows whose final
disagreement is between Grundy values 2 and 3. -/
theorem exact_time (k : Nat) (hi : 2 ≤ i) :
    (∀ f g, (game k).Legal (start k i) f → (game k).Legal (start k i) g →
      ∀ m, start k i+time k i ≤ m → f m=g m) ∧
    (∃ f g, (game k).Legal (start k i) f ∧ (game k).Legal (start k i) g ∧
      (∀ j, j < 2 → f (start k i+j) ≤ 1 ∧ g (start k i+j) ≤ 1) ∧
      f (start k i+time k i-1)=2 ∧ g (start k i+time k i-1)=3) := by
  obtain ⟨f,hf,bf,ef⟩ := witness k hi true
  obtain ⟨g,hg,bg,eg⟩ := witness k hi false
  exact ⟨fun _ _ h q _ => by_scale hi
    (by have := width_large k i;unfold start;omega) h q,
    f,g,hf,hg,fun j hj => ⟨bf j hj,bg j hj⟩,ef,eg⟩

private theorem next_scale (k a : Nat) :
    ∃ i, 2 ≤ i ∧ a+2 ≤ width k i ∧ width k i ≤ max (d k^3) (d k*(a+2)) := by
  have hd := large k
  suffices aux : ∀ j, a+2 ≤ width k (j+2) →
      ∃ i, 2 ≤ i ∧ a+2 ≤ width k i ∧ width k i ≤ max (d k^3) (d k*(a+2)) by
    exact aux a (by unfold width;have := Nat.lt_pow_self (n := a+2+1) (by omega : 1 < d k);omega)
  intro j
  induction j with
  | zero => exact fun h => ⟨2,by omega,h,Nat.le_max_left _ _⟩
  | succ j ih =>
    intro h
    by_cases small : a+2 ≤ width k (j+2)
    · exact ih small
    refine ⟨j+2+1,by omega,h,?_⟩
    rw [wider,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_max_right _ _)

/-- For arbitrary starts the absolute agreement endpoint is at most
ten thirds times the next scale. -/
theorem linear (hf : (game k).Legal a f) (hg : (game k).Legal a g)
    (late : 10*max (d k^3) (d k*(a+2)) ≤ 3*m) : f m=g m := by
  obtain ⟨i,hi,early,cap⟩ := next_scale k a
  apply by_scale hi early hf hg
  have hd := large k
  have w := width_large k i
  have t := gap_eq k i
  have e := Nat.mul_le_mul_right (gap k i) (by omega : 3 ≤ d k-1)
  unfold start time front
  omega

theorem pointwise (k : Nat) : (game k).Pointwise :=
  fun a _ _ h g => ⟨10*max (d k^3) (d k*(a+2)),fun _ _ => linear h g (by omega)⟩

theorem no_uniform (k c : Nat) : ¬(game k).PaperBound c := by
  intro bad
  obtain ⟨_,f,g,h,q,_,a,b⟩ := exact_time k (i := c+2) (by omega)
  have hd := large k
  have big : c+2+1 < width k (c+2) := Nat.lt_pow_self (by omega)
  have le : c+1 ≤ time k (c+2) := by unfold time front;omega
  have e := (game k).tail bad h q (m := start k (c+2)+time k (c+2)-1) (by omega)
  omega

theorem separation (k : Nat) :
    IMark.Long.Complexity.Automatic (d k) (game k).value ∧
    (game k).Pointwise ∧ ¬∃ c, (game k).PaperBound c :=
  ⟨automatic k,pointwise k,fun ⟨c,h⟩ => no_uniform k c h⟩

end IMark.Driven.OneModThree
