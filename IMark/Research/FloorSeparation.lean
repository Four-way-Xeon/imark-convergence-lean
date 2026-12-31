import IMark.Research.Floor

/-!
# A strict lower density gap from uniform convergence

At each aligned cut we specify a possible second history. The weighted
score is four times the count score plus a grade in {0,1,2,3}. Equality
in a single weighted comparison carries the proposed history to the next
one, with a zero-status disagreement in the new history. This permits
arbitrary concatenation. With a uniform bound c, any sequence of L
comparisons with 72L ≥ c must gain at least one unit.
-/

namespace IMark.Long.Floor

open Density Tracks

def weighted (s g : Nat → Nat) (n : Nat) := 4*s n + g n

/-- The low bit of the seed specifies whether the most recent heap is zero. -/
def Encodes (v : Nat) (h f : Nat → Nat) (n : Nat) : Prop :=
  ∀ k, k < v → (f (n-1-k) = 0 ↔ (h n).testBit k = true)

def Same (u v : Nat) (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ k, k < v → (f (n-1-k) = 0 ↔ value u v (n-1-k) = 0)

def Carries (u v : Nat) (w h f : Nat → Nat) (n : Nat) : Prop :=
  432+w n ≤ 20*count u v n 72+w (n+72) ∧
  (432+w n = 20*count u v n 72+w (n+72) →
    Encodes v h f (n+72) ∧ ¬ Same u v f (n+72))

structure Separation (u v : Nat) (s g h : Nat → Nat) : Prop where
  row : Row u v
  small : ∀ n, s n ≤ 9
  tiny : ∀ n, g n ≤ 3
  step : ∀ j, 2 ≤ j → ∀ a f, a+v ≤ 72*j → Follows u v a f → Encodes v h f (72*j) →
    Carries u v (weighted s g) h f (72*j)

/-- Lower Banach density 3/10 in integer form, in conjunction with
the unconditional lower bound. Intervals may have different origins. -/
def Sharp (u v : Nat) : Prop :=
  ∀ K M : Nat, 0 < K → ∃ a n : Nat, M ≤ n ∧ 10*count u v a n ≤ 3*n + n/K

/-- Total equality is equivalent to equality in each of the L comparisons. -/
def Tight (u v : Nat) (s g : Nat → Nat) (j L : Nat) : Prop :=
  432*L+weighted s g (72*j) = 20*count u v (72*j) (72*L)+weighted s g (72*(j+L))

namespace Separation

variable {u v a i j k c L : Nat} {s g h f : Nat → Nat}

private def trial (u v a : Nat) (h : Nat → Nat) (m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a+v ≤ m then
    mex (trial u v a h (m-v) :: trial u v a h (m-u) :: divValues u v m)
  else if (h (a+v)).testBit (a+v-1-m) then 0 else 1
termination_by m

/-- Every proposed bit history can be realized by a legal zero-one seed. -/
theorem start (r : Row u v) (hj : 2 ≤ j) (h : Nat → Nat) :
    ∃ f, Legal u v (72*j-v) f ∧ Encodes v h f (72*j) := by
  unfold Row at r
  have e : 72*j-v+v = 72*j := by omega
  refine ⟨trial u v (72*j-v) h,⟨?_,?_⟩,?_⟩
  · intro m hm
    rw [trial,ite_eq_left (by omega)]
  · intro m hl hr
    rw [trial,ite_eq_right (by omega)]
    simp only [moves,ite_eq_left (by omega : 0 < v ∧ v ≤ m),List.length_cons]
    split <;> omega
  intro k hk
  rw [trial,ite_eq_right (by omega),e,show 72*j-1-(72*j-1-k)=k by omega]
  split <;> simp_all

private theorem single (p : Separation u v s g h) (hj : 2 ≤ j) :
    432+weighted s g (72*j) ≤ 20*count u v (72*j) 72 + weighted s g (72*j+72) := by
  obtain ⟨_,hf,hs⟩ := start p.row hj h
  have hr := p.row
  unfold Row at hr
  exact (p.step j hj _ _ (by omega) hf.1 hs).1

theorem profile (p : Separation u v s g h) : Profile u v s := by
  refine ⟨p.row,p.small,?_⟩
  intro j hj
  have he := p.single hj
  have := p.tiny (72*j+72)
  unfold weighted at he
  omega

private def level (u v : Nat) (s g : Nat → Nat) (j : Nat) :=
  20*count u v 0 (72*j) + weighted s g (72*j)

private theorem shift (u v j : Nat) :
    count u v 0 (72*(j+1)) = count u v 0 (72*j)+count u v (72*j) 72 := by
  rw [count,Nat.mul_succ,total_add,Nat.zero_add]
  rfl

private theorem increase (p : Separation u v s g h) (hj : 2 ≤ j) :
    432 + level u v s g j ≤ level u v s g (j+1) := by
  have := p.single hj
  unfold level
  rw [shift,Nat.mul_succ 72]
  omega

private theorem rise (p : Separation u v s g h) (hj : 2 ≤ j) (k : Nat) :
    432*k+level u v s g j ≤ level u v s g (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := p.increase (show 2 ≤ j+k by omega)
    rw [← Nat.add_assoc j k]
    omega

private theorem propagate (p : Separation u v s g h) (hj : 2 ≤ j)
    (ha : a+v ≤ 72*j) (hf : Follows u v a f) (hs : Encodes v h f (72*j))
    (he : 432*k+level u v s g j = level u v s g (j+k)) :
    Encodes v h f (72*(j+k)) ∧ (0 < k → ¬ Same u v f (72*(j+k))) := by
  induction k with
  | zero => exact ⟨hs, by omega⟩
  | succ k ih =>
    have hk : 2 ≤ j+k := by omega
    rw [← Nat.add_assoc j k] at he
    have hb := p.rise hj k
    have ht := p.increase hk
    have hh := (ih (by omega)).1
    have e : 432+level u v s g (j+k) = level u v s g (j+k+1) := by omega
    unfold level at e
    rw [shift,Nat.mul_succ 72] at e
    have out := (p.step _ hk a f (by omega) hf hh).2 (by omega)
    rw [← Nat.add_assoc j k,Nat.mul_succ 72]
    exact ⟨out.1,fun _ => out.2⟩

/-- A tight run of k comparisons supplies an actual legal initial guess
with a surviving disagreement after 72k updates. -/
theorem witness (p : Separation u v s g h) (hj : 2 ≤ j) (hk : 0 < k)
    (he : 432*k+weighted s g (72*j) =
      20*count u v (72*j) (72*k)+weighted s g (72*(j+k))) :
    ∃ f, Legal u v (72*j-v) f ∧ ¬ Same u v f (72*(j+k)) := by
  obtain ⟨f,hf,hs⟩ := start p.row hj h
  have hr := p.row
  unfold Row at hr
  refine ⟨f,hf,(p.propagate hj (by omega) hf.1 hs ?_).2 hk⟩
  unfold level count
  rw [Nat.mul_add,total_add (mark u v) 0 (72*j),Nat.zero_add]
  unfold count at he
  rw [Nat.mul_add] at he
  omega

private theorem gain (p : Separation u v s g h) (hc : PaperBound u v c)
    (hL : c ≤ 72*L) (hj : 2 ≤ j) :
    432*L+level u v s g j + 1 ≤ level u v s g (j+L) := by
  have hr := p.row
  unfold Row at hr
  have hvc := hc.1
  have hu : 0 < u := by omega
  have hv : u < v := by omega
  have hb := p.rise hj L
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_le_of_ne hb
  intro he
  obtain ⟨f,hf,hs⟩ := start p.row hj h
  apply (p.propagate hj (by omega) hf.1 hs he).2 (by omega)
  intro t ht
  rw [hc.tail hu hv hf (real_legal hu hv _) (by omega)]

private def Gain (u v : Nat) (s g : Nat → Nat) (L : Nat) : Prop :=
  ∀ j, 2 ≤ j → 432*L+level u v s g j + 1 ≤ level u v s g (j+L)

private theorem many (hg : Gain u v s g L) (hj : 2 ≤ j) (q : Nat) :
    432*(L*q)+level u v s g j+q ≤ level u v s g (j+L*q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := hg _ (show 2 ≤ j+L*q by omega)
    rw [Nat.mul_succ L,← Nat.add_assoc j]
    omega

private theorem aligned_of_gain (p : Separation u v s g h) (hg : Gain u v s g L)
    (hj : 2 ≤ j) (q : Nat) :
    6*(72*(L*q)) + q ≤ 20*count u v (72*j) (72*(L*q)) + 39 := by
  have hm := many hg hj q
  have hs := p.small (72*j+72*(L*q))
  have hg := p.tiny (72*j+72*(L*q))
  unfold level count weighted at hm
  rw [Nat.mul_add,total_add (mark u v) 0 (72*j),Nat.zero_add] at hm
  unfold count
  omega

private theorem interval (p : Separation u v s g h) (hg : Gain u v s g L) (a n : Nat) :
    6*n + (n-144)/(72*L) ≤ 20*count u v a n + 615 := by
  let j := max 2 ((a+71)/72)
  have hj : 2 ≤ j := by unfold j; omega
  have ha : a ≤ 72*j ∧ 72*j ≤ a+144 := by unfold j; omega
  by_cases hn : n < 144
  · have := p.profile.lower a n
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_div]
    omega
  let q := (n-144)/(72*L)
  have len : 72*(L*q) ≤ n-144 := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  let x := 72*j-a
  let y := n-x-72*(L*q)
  have hx : a+x = 72*j := by unfold x; omega
  have hy : n = x+72*(L*q)+y := by unfold x y; omega
  have h₀ := p.profile.lower a x
  have h₁ := p.aligned_of_gain hg hj q
  have h₂ := p.profile.lower (a+(x+72*(L*q))) y
  have he := total_add (mark u v) a (x+72*(L*q)) y
  rw [← hy,total_add (mark u v) a x,hx] at he
  unfold count at h₀ h₁ h₂ ⊢
  omega

theorem aligned (p : Separation u v s g h) (hc : PaperBound u v c)
    (hL : c ≤ 72*L) (hj : 2 ≤ j) (q : Nat) :
    6*(72*(L*q)) + q ≤ 20*count u v (72*j) (72*(L*q)) + 39 :=
  p.aligned_of_gain (fun _ => p.gain hc hL) hj q

/-- For L = ceil(c/72) the uniform lower density is at least
3/10 + 1/(1440L). The displayed estimate uses integer arithmetic. -/
theorem strict (p : Separation u v s g h) (hc : PaperBound u v c)
    (hL : c ≤ 72*L) (a n : Nat) :
    6*n + (n-144)/(72*L) ≤ 20*count u v a n + 615 :=
  p.interval (fun _ => p.gain hc hL) a n

private theorem not_gain (p : Separation u v s g h) (hs : Sharp u v)
    (hp : 0 < L) (hg : Gain u v s g L) : False := by
  let d := 72*L
  have hd : 0 < d := by unfold d;omega
  obtain ⟨a,n,hn,he⟩ := hs (d*4) (d*2000+144) (by omega)
  have ht := p.interval hg a n
  let q := (n-144)/d
  have hq : 2000 ≤ q := by
    rw [show q=(n-144)/d from rfl,Nat.le_div_iff_mul_le hd,Nat.mul_comm]
    exact Nat.le_sub_of_add_le hn
  have hl : n < d*(q+3) := by
    have e : n-144 < d*(q+1) := Nat.lt_mul_div_succ _ hd
    rw [Nat.mul_add] at e ⊢
    unfold d at *
    omega
  have h₄ : 4*(n/(d*4)) < q+3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) hl
  change 6*n + q ≤ _ at ht
  omega

/-- The lower density is sharp exactly when there are arbitrarily long
strings of comparisons with no gain at all. -/
theorem sharp_iff (p : Separation u v s g h) :
    Sharp u v ↔ ∀ L, 0 < L → ∃ j, 2 ≤ j ∧ Tight u v s g j L := by
  constructor
  · intro hs L hL
    apply Classical.byContradiction
    intro bad
    apply p.not_gain hs hL
    intro j hj
    have ht := p.rise hj L
    apply Nat.succ_le_of_lt
    apply Nat.lt_of_le_of_ne ht
    intro he
    apply bad
    refine ⟨j,hj,?_⟩
    unfold level count at he
    rw [Nat.mul_add,total_add (mark u v) 0 (72*j),Nat.zero_add] at he
    unfold Tight count
    rw [Nat.mul_add]
    omega
  intro ht K M hK
  let r := M+K+1
  obtain ⟨j,_,he⟩ := ht r (by unfold r;omega)
  have := p.small (72*j)
  have := p.tiny (72*j)
  have hq : 20 ≤ (72*r)/K := by rw [Nat.le_div_iff_mul_le hK];unfold r;omega
  unfold Tight weighted at he
  exact ⟨72*j,72*r,by unfold r;omega,by omega⟩

/-- A sharp lower density rules out a finite uniform settling time. -/
theorem no_uniform (p : Separation u v s g h) (hs : Sharp u v) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  exact p.not_gain hs (L := c+1) (by omega) (fun _ => p.gain hc (by omega))

end Separation
end IMark.Long.Floor
