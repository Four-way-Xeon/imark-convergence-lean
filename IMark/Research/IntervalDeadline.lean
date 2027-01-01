import IMark.Research.IntervalDescent

/-!
# A common deadline from each start

Each layer j costs at most t−j generations. Even the shortest
left block after generation zero has room to force its first prediction.
No bound on the initial guesses is needed.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d i n m j g k a b u : Nat} {f : Nat → Nat}

theorem next_start (t d i : Nat) :
    start t d (i+1+1)=d*start t d (i+1)+1 := by
  rw [start,beta,start]

theorem left_length (t d i : Nat) (le : t≤d+1) :
    alpha d (i+1)+1=start t d (i+1)+d^(i+1)*(d+1-t) := by
  induction i with
  | zero =>
    rw [alpha,alpha,start,beta,Nat.pow_one,Nat.mul_sub]
    have := Nat.mul_le_mul_left d le
    omega
  | succ i ih =>
    rw [alpha,ih,next_start,Nat.mul_add,show d^(i+1+1)=d*d^(i+1) from Nat.pow_succ',Nat.mul_assoc]
    omega

theorem roomy (c : Clock R t d) (i : Nat) :
    start t d (i+1)+2*t ≤ alpha d (i+1) := by
  have ht := c.size
  have hd := c.large
  have len := left_length t d i (by omega)
  have le := Nat.mul_le_mul (Nat.le_self_pow (by omega : i+1≠0) d) (by omega : 2≤d+1-t)
  omega

theorem gain (c : Clock R t d) (h : Layer R f a (start t d (i+1)) j)
    (lt : j<t) :
    Low R f (start t d (i+1+(t-j))) (j+1) := by
  let s := start t d (i+1)
  have ht := c.size
  have room : s+2*t ≤ alpha d (i+1) := c.roomy i
  have tr : R.value (s+t+j)=j := by
    rw [(c.pattern (i+1)).left _ (by change s ≤ _;omega) (by omega),
      show s+t+j-start t d (i+1)=t+j by change s+t+j-s=t+j;omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt lt]
  obtain ⟨x,l,r,e⟩ := c.nearby h (by change s ≤ _;omega) tr
  have le : start t d (i+1) ≤ x := by change s ≤ x;omega
  have hi : x<alpha d (i+1) := by omega
  have ph := (c.pattern (i+1)).left x le hi
  have sm := Nat.mod_lt (x-start t d (i+1)) (by omega : 0<t)
  have ge : j ≤ (x-start t d (i+1))%t := by
    by_cases low : (x-start t d (i+1))%t<j
    · have := (h.low x le _ low).mpr ph;omega
    omega
  obtain ⟨y,ly,ry,fy,ty⟩ := c.descent h le e le hi rfl ge
    (c.monotone (by omega : i+1+((x-start t d (i+1))%t-j)+1≤i+1+(t-j)))
  exact fun n hn => c.retained h ly fy ty n (by omega)

/-- The number of generations budgeted for the first j scores. -/
def cost (t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => cost t j+(t-j)

theorem cost_exact (le : j≤t) : 2*cost t j+j*(j-1)=2*t*j := by
  induction j with
  | zero => simp [cost]
  | succ j ih =>
    have prev := ih (by omega)
    rw [cost,Nat.add_sub_cancel,Nat.succ_mul j j,Nat.mul_succ (2*t)]
    cases j with
    | zero => simp at *;omega
    | succ j =>
      rw [Nat.add_sub_cancel,Nat.succ_mul j j] at prev
      rw [Nat.mul_succ (j+1),Nat.succ_mul j j]
      omega

theorem levels (c : Clock R t d) (h : R.Follows a f) (ha : a+R.w ≤ start t d (i+1))
    (le : j≤t) :
    Low R f (start t d (i+1+cost t j)) j := by
  induction j with
  | zero => exact fun n _ k hk => False.elim (by omega)
  | succ j ih =>
    have bound := Nat.le_trans ha (c.monotone (by omega : i+1≤i+1+cost t j))
    have low := ih (by omega)
    rw [cost,← Nat.add_assoc,show i+1+cost t j=i+cost t j+1 by omega]
    rw [show i+1+cost t j=i+cost t j+1 by omega] at bound low
    exact c.gain ⟨h,bound,low⟩ le

theorem deadline (c : Clock R t d) (h : R.Follows a f)
    (ha : a+R.w ≤ start t d (i+1)) (hn : start t d (i+1+cost t t) ≤ n) :
    f n=R.value n := by
  have low := c.levels h ha (Nat.le_refl t)
  have bound := Nat.le_trans ha (c.monotone (by omega : i+1≤i+1+cost t t))
  have ht := c.size
  have hw := c.width
  have len := c.widthA (i+1+cost t t)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases first : n<start t d (i+1+cost t t)+R.w
    · have tr := (c.pattern (i+1+cost t t)).left n hn (by omega)
      have small := Nat.mod_lt (n-start t d (i+1+cost t t)) (by omega : 0<t)
      exact (low n hn _ (by omega : R.value n<t)).mpr rfl
    rw [h n (by omega),(R.true_legal a).1 n (by omega)]
    have e : R.S.map (fun s => f (n-s))=R.S.map (fun s => R.value (n-s)) := by
      apply List.map_congr_left
      intro s hs
      have := R.steps_le s hs
      exact ih _ (by omega) (by omega)
    rw [e]

theorem late_start (c : Clock R t d) (a : Nat) :
    ∃ i, a+R.w ≤ start t d (i+1) ∧ start t d (i+1) ≤ d*(a+t)+1 := by
  suffices p : ∀ k, a+R.w ≤ start t d (k+1) →
      ∃ i, a+R.w ≤ start t d (i+1) ∧ start t d (i+1) ≤ d*(a+t)+1 from
    p (a+R.w) (by have := c.late (a+R.w+1);omega)
  intro k
  have hw := c.width
  induction k with
  | zero =>
    intro p
    refine ⟨0,p,?_⟩
    rw [start,beta,Nat.mul_add];omega
  | succ k ih =>
    intro p
    by_cases early : a+R.w ≤ start t d (k+1)
    · exact ih early
    refine ⟨k+1,p,?_⟩
    rw [next_start]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem start_bound (c : Clock R t d) (i k : Nat) :
    start t d (i+1+k)+1 ≤ d^k*(start t d (i+1)+1) := by
  have hd := c.large
  have ht := c.size
  induction k with
  | zero => simp
  | succ k ih =>
    have le := Nat.mul_le_mul_left d ih
    rw [Nat.mul_add d _ 1,Nat.mul_one] at le
    rw [Nat.pow_succ',Nat.mul_assoc,show i+1+(k+1)=i+k+1+1 by omega,next_start,
      show i+k+1=i+1+k by omega]
    omega

/-- An absolute deadline, linear in the starting heap. -/
theorem linear (c : Clock R t d) (h : R.Follows a f)
    (hn : d^(cost t t)*(d*(a+t)+2) ≤ n+1) : f n=R.value n := by
  obtain ⟨i,lo,hi⟩ := c.late_start a
  have le := Nat.le_trans (c.start_bound i (cost t t))
    (Nat.mul_le_mul_left _ (by omega : start t d (i+1)+1≤d*(a+t)+2))
  exact c.deadline h lo (by omega)

theorem pointwise (c : Clock R t d) : R.Pointwise := by
  intro a f g hf hg
  refine ⟨d^(cost t t)*(d*(a+t)+2),fun n hn => ?_⟩
  rw [c.linear hf.1 (by omega : d^(cost t t)*(d*(a+t)+2) ≤ n+1),
    c.linear hg.1 (by omega : d^(cost t t)*(d*(a+t)+2) ≤ n+1)]

end IMark.Driven.IntervalSteps.Clock
