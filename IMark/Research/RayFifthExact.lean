import IMark.Research.RayFifthFront

/-!
# Two infinite families close to the starred games

Use the starred subtraction pairs and replace the two division moves
by the single exact divisor d congruent to 1 modulo five. Both families
have automatic full Grundy values and converge from every fixed start.
Neither has a uniform bound. There are exact linear delays at all
powers P=d^h, h≥3, from starts P−4 and 2P−3 respectively.
-/

namespace IMark.Driven.Fifth

variable {t : Kind} {k i a m : Nat} {f g : Nat → Nat}

def start (t : Kind) (k i : Nat) := origin t k i-v t

theorem gap_eq (t : Kind) (k i : Nat) :
    (d t k-1)*gap t k i+d t k=width t k i := by
  have hd := large t k
  induction i with
  | zero => simp [gap,width]
  | succ i ih =>
    rw [gap,Nat.mul_add,Nat.add_assoc,ih,wider,Nat.mul_comm (width t k i),
      ← Nat.succ_mul,show (d t k-1).succ=d t k by omega]

theorem time_eq (t : Kind) (k i : Nat) :
    time t k i = jump t*(width t k i+(width t k i-d t k)/(d t k-1))+v t+1 := by
  have hd := large t k
  have e : width t k i-d t k=(d t k-1)*gap t k i := by have := gap_eq t k i;omega
  rw [time,front,e,Nat.mul_div_cancel_left _ (by omega),Nat.mul_add,
    Nat.mul_comm (jump t),Nat.mul_comm (jump t)]

private theorem substantial (t : Kind) (k : Nat) (hi : 2 ≤ i) :
    v t ≤ start t k i ∧ start t k i+v t = origin t k i := by
  have b := bounds t
  have hd := large t k
  have w := size t k i
  have a := Nat.le_mul_of_pos_right (width t k i) b.1
  have g : 6 ≤ gap t k i := by
    cases i with
    | zero => omega
    | succ i => rw [gap];have := size t k i;omega
  have c := Nat.le_mul_of_pos_left (gap t k i) (by omega : 0 < d t k-1)
  have e := gap_eq t k i
  unfold start origin
  omega

private theorem witness (t : Kind) (k : Nat) (hi : 2 ≤ i) (b : Bool) :
    ∃ f, (game t k).Legal (start t k i) f ∧
      (∀ j, j < v t → f (start t k i+j) ≤ 2) ∧
      f (start t k i+time t k i-1)=(if b then 3 else 2) := by
  let R := game t k
  let x := seed t (level i) b
  let s := start t k i
  have hw : R.w=v t := rfl
  have low := (substantial t k hi).1
  have enter : s+R.w=origin t k i := (substantial t k hi).2
  have bd := bounds t
  obtain ⟨f,hf,valid,matchF⟩ := R.realize s x
  have init (j : Nat) (hj : j < v t) : f (s+j) ≤ 2 := by
    rw [← matchF j hj]
    exact (seeds t (level i) (high hi) b).2 ⟨_,by omega⟩ hj
  refine ⟨f,⟨hf,?_⟩,init,?_⟩
  · intro m lo top
    change s ≤ m at lo
    change m < s+v t at top
    have p := init (m-s) (by omega)
    rw [Nat.add_sub_of_le lo] at p
    have bound : R.w ≤ m := Nat.le_trans low lo
    rw [R.all_moves bound,List.length_append,List.length_map]
    change f m ≤ 2+_
    omega
  let j := front t k i+v t-1
  have jEq : j+1=front t k i+v t := by unfold j;omega
  have run := R.steps_frame hf valid matchF j
  rw [enter,jEq] at run
  have digit : R.atDigit (steps R.update (origin t k i) (front t k i+v t) x) 0 =
      (if b then 3 else 2) := last t k hi b
  rw [run] at digit
  have read : R.Matches (s+j+1) f (R.frame (s+j+1) f) :=
    R.frame_matches (fun m hm => valid m (by omega))
  rw [read 0 R.positive] at digit
  rw [show start t k i+time t k i-1=s+j+1+0 by unfold time;unfold s;omega]
  exact digit

theorem by_scale (hi : 2 ≤ i) (early : a+v t ≤ origin t k i)
    (hf : (game t k).Legal a f) (hg : (game t k).Legal a g)
    (late : start t k i+time t k i ≤ m) : f m=g m := by
  have hw : (game t k).w=v t := rfl
  have e := (substantial t k hi).2
  have eq : a+(game t k).w+(start t k i-a+time t k i)=origin t k i+time t k i := by
    rw [hw];omega
  have reset : Reset (game t k).update (origin t k i) (time t k i) :=
    fun x y => (complete t k hi x).trans (complete t k hi y).symm
  apply (game t k).agreement hf hg
    (reset_inside (t := start t k i-a+time t k i) reset early
      (by rw [eq];exact Nat.le_refl _))
  rw [hw]
  have : v t ≤ time t k i := by unfold time;omega
  omega

theorem exact_time (t : Kind) (k : Nat) (hi : 2 ≤ i) :
    (∀ f g, (game t k).Legal (start t k i) f → (game t k).Legal (start t k i) g →
      ∀ m, start t k i+time t k i ≤ m → f m=g m) ∧
    (∃ f g, (game t k).Legal (start t k i) f ∧ (game t k).Legal (start t k i) g ∧
      (∀ j, j < v t → f (start t k i+j) ≤ 2 ∧ g (start t k i+j) ≤ 2) ∧
      f (start t k i+time t k i-1)=2 ∧ g (start t k i+time t k i-1)=3) := by
  obtain ⟨f,hf,bf,ef⟩ := witness t k hi false
  obtain ⟨g,hg,bg,eg⟩ := witness t k hi true
  exact ⟨fun _ _ h q _ => by_scale hi (Nat.le_of_eq (substantial t k hi).2) h q,
    f,g,hf,hg,fun j hj => ⟨bf j hj,bg j hj⟩,ef,eg⟩

private theorem next_scale (t : Kind) (k a : Nat) :
    ∃ i, 2 ≤ i ∧ a+v t ≤ origin t k i ∧
      origin t k i ≤ max (d t k^3*u t) (d t k*(a+v t)) := by
  have hd := large t k
  suffices aux : ∀ j, a+v t ≤ origin t k (j+2) →
      ∃ i, 2 ≤ i ∧ a+v t ≤ origin t k i ∧
        origin t k i ≤ max (d t k^3*u t) (d t k*(a+v t)) by
    apply aux (a+v t)
    have big : a+v t+2+1 < width t k (a+v t+2) := Nat.lt_pow_self (by omega)
    exact Nat.le_trans (by omega : a+v t ≤ width t k (a+v t+2))
      (Nat.le_mul_of_pos_right _ (bounds t).1)
  intro j
  induction j with
  | zero => exact fun h => ⟨2,by omega,h,Nat.le_max_left _ _⟩
  | succ j ih =>
    intro h
    by_cases small : a+v t ≤ origin t k (j+2)
    · exact ih small
    refine ⟨j+2+1,by omega,h,?_⟩
    have e : origin t k (j+2+1)=d t k*origin t k (j+2) := by
      rw [origin,origin,wider,Nat.mul_comm (width t k (j+2)),Nat.mul_assoc]
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_max_right _ _)

theorem linear (hf : (game t k).Legal a f) (hg : (game t k).Legal a g)
    (late : 14*max (d t k^3*u t) (d t k*(a+v t)) ≤ 5*m) : f m=g m := by
  obtain ⟨i,hi,early,cap⟩ := next_scale t k a
  apply by_scale hi early hf hg
  have hd := large t k
  have e := gap_eq t k i
  have h := Nat.mul_le_mul_right (gap t k i) (by omega : 5 ≤ d t k-1)
  have a' := (substantial t k hi).2
  have lo : 14*origin t k i ≤ 5*m := by omega
  unfold time front jump
  unfold origin at a' lo
  have options : u t=1 ∨ u t=2 := by unfold u;split <;> omega
  rcases options with x|x <;> rw [x] at a' lo ⊢ <;> omega

theorem pointwise (t : Kind) (k : Nat) : (game t k).Pointwise :=
  fun a _ _ f g => ⟨14*max (d t k^3*u t) (d t k*(a+v t)),
    fun _ _ => linear f g (by omega)⟩

theorem no_uniform (t : Kind) (k c : Nat) : ¬(game t k).PaperBound c := by
  intro bad
  obtain ⟨_,f,g,h,q,_,a,b⟩ := exact_time t k (i := c+2) (by omega)
  have hd := large t k
  have big : c+2+1 < width t k (c+2) := Nat.lt_pow_self (by omega)
  have grow := Nat.le_mul_of_pos_right (width t k (c+2)) (digits t).1
  have le : c+1 ≤ time t k (c+2) := by unfold time front;omega
  have e := (game t k).tail bad h q (m := start t k (c+2)+time t k (c+2)-1) (by omega)
  omega

theorem separation (t : Kind) (k : Nat) :
    IMark.Long.Complexity.Automatic (d t k) (game t k).value ∧
    (game t k).Pointwise ∧ ¬∃ c, (game t k).PaperBound c :=
  ⟨automatic t k,pointwise t k,fun ⟨c,h⟩ => no_uniform t k c h⟩

end IMark.Driven.Fifth
