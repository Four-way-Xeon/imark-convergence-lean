import IMark.Research.RayWeightAutomatic
import IMark.Research.ConePhase

/-!
# From high projection weight to long runs of unit growth

The proof works in any residue modulo five. If the weight at the
right endpoint is at least 6H then every break of unit growth in
the preceding H steps is divisible by a smooth product bigger than
5H. Give it the dyadic exponent of that product, capped at k where
2^k is at least 5H. No two breaks receive the same label. Splitting
the interval into k+2 pieces therefore leaves one without a break.
-/

namespace IMark.Long.OffsetGrid.Runs

open Rank LastCenter

variable {u v x y a n t i j p q k H r : Nat}

/-- A break in a specified residue. -/
def Turn (u v r x : Nat) := x%5 = r ∧ weight u v x < weight u v (x-5)+1

instance (u v r x : Nat) : Decidable (Turn u v r x) := by unfold Turn; infer_instance

private theorem large_factor (g : Star u v) (hs : Safe u v x)
    (high : 5*H ≤ weight u v x) (d : Turn u v r x) :
    ∃ i j, 5*H < 2^i*3^j ∧ 2^i*3^j ∣ x := by
  obtain ⟨i,j,m,t,z,e,c⟩ := minimum g hs
  have zero : t = 0 := by
    cases t with
    | zero => rfl
    | succ t =>
      have cap := factor_cost g.pos.1 g.pos.2 (by unfold Star at g; omega) z
        (Factor.one.two.pow i) (n := x-5) (t := t) (k := j) (by
          simp only [Nat.mul_one]
          omega)
      simp only [Nat.mul_one] at cap
      have := d.2
      omega
  subst t
  rw [Nat.zero_mul,Nat.add_zero,← Nat.mul_assoc] at e
  have size := Nat.le_mul_of_pos_right (2^i) (Nat.pow_pos (n := j) (by decide : 0 < 3))
  rw [Nat.mul_succ] at c
  exact ⟨i,j,by omega,⟨m,e.symm⟩⟩

private theorem unique_scale (gap : x < y) (close : y ≤ x+5*H)
    (large : 5*H < 2^i*3^j) (first : 2^i*3^j ∣ x) (second : 2^i*3^q ∣ y)
    (le : j ≤ q) : False := by
  have d := Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl (2^i)) (Nat.pow_dvd_pow 3 le)) second
  have b := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub d first)
  omega

private theorem distinct (gap : x < y) (close : y < x+5*H) (power : 5*H ≤ 2^k)
    (large : 5*H < 2^i*3^j) (first : 2^i*3^j ∣ x)
    (big : 5*H < 2^p*3^q) (second : 2^p*3^q ∣ y) :
    min i k ≠ min p k := by
  intro eq
  by_cases same : p = i
  · subst p
    rcases Nat.le_total j q with le|le
    · exact unique_scale gap (by omega) large first second le
    have d := Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl (2^i)) (Nat.pow_dvd_pow 3 le)) first
    have b := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub second d)
    omega
  have li : 2^k ∣ x := Nat.dvd_trans (Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (by omega : k ≤ i)) _) first
  have lp : 2^k ∣ y := Nat.dvd_trans (Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (by omega : k ≤ p)) _) second
  have b := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub lp li)
  omega

private theorem steady (g : Star u v)
    (safe : ∀ x, n ≤ x → x ≤ n+5*t → x%5 = n%5 → Safe u v x)
    (none : ∀ x, n < x → x ≤ n+5*t → ¬ Turn u v (n%5) x) : Run u v n t := by
  intro s hs
  induction s with
  | zero => simp
  | succ s ih =>
    have eq := ih (by omega)
    have up := increase g (safe (n+5*s) (by omega) (by omega) (by omega)) 1
    have lower := none (n+5*(s+1)) (by omega) (by omega)
    unfold Turn at lower
    rw [show n+5*(s+1)-5=n+5*s by omega] at lower
    rw [show n+5*s+1*5=n+5*(s+1) by omega] at up
    omega

/-- The left endpoint itself need not be free of breaks. The statement
is unconditional on multiples of five and holds on all late rows. -/
theorem extract (g : Star u v) (safe : ∀ x, a ≤ x → x ≤ a+5*H → x%5 = a%5 → Safe u v x)
    (high : 6*H ≤ weight u v (a+5*H)) (power : 5*H ≤ 2^k) (room : t*(k+2) ≤ H) :
    ∃ n, a ≤ n ∧ n+5*t ≤ a+5*H ∧ n%5 = a%5 ∧ Run u v n t := by
  let start i := a+5*(t*i)
  have inside (i : Nat) (hi : i < k+2) :
      a ≤ start i ∧ start i+5*t ≤ a+5*H ∧ start i%5=a%5 := by
    have gap := Nat.mul_le_mul_left t (show i+1 ≤ k+2 by omega)
    rw [Nat.mul_succ] at gap
    unfold start
    omega
  apply Classical.byContradiction
  intro bad
  have plenty : k+2 ≤ (List.range (k+1)).length := by
    apply Cascade.Change.charge (P := fun b label => ∃ x i j, start b < x ∧ x ≤ start b+5*t ∧
      5*H < 2^i*3^j ∧ 2^i*3^j ∣ x ∧ min i k = label)
    · intro b hb
      obtain ⟨lo,up,d⟩ := inside b hb
      have hit : ∃ x, start b < x ∧ x ≤ start b+5*t ∧ Turn u v (a%5) x := by
        apply Classical.byContradiction
        intro no
        apply bad
        refine ⟨start b,lo,up,d,steady g ?_ ?_⟩
        · exact fun x l h e => safe x (by omega) (by omega) (by omega)
        intro x l h e
        rw [d] at e
        exact no ⟨x,l,h,e⟩
      obtain ⟨x,l,h,e⟩ := hit
      have sx := safe x (by omega) (by omega) e.1
      let j := (a+5*H-x)/5
      have rhs := increase g sx j
      have res := e.1
      rw [show x+j*5=a+5*H by unfold j; omega] at rhs
      obtain ⟨i,s,large,dv⟩ := large_factor (H := H) g sx (by unfold j at rhs; omega) e
      exact ⟨min i k,List.mem_range.mpr (by omega),x,i,s,l,h,large,dv,rfl⟩
    intro b c lt hc label l r
    obtain ⟨x,i,j,x₁,x₂,big,first,left⟩ := l
    obtain ⟨y,p,q,y₁,y₂,larger,second,right⟩ := r
    have gap := Nat.mul_le_mul_left t (show b+1 ≤ c by omega)
    rw [Nat.mul_succ] at gap
    have cl := (inside c hc).2.1
    have bl := (inside b (by omega)).1
    have ordered : x < y := by unfold start at x₂ y₁; omega
    exact distinct ordered (by omega) power big first larger second (left.trans right.symm)
  rw [List.length_range] at plenty
  omega

private theorem large_k (t : Nat) : ∃ k, 5*(t*(k+2)) ≤ 2^k := by
  have square (k : Nat) (hk : 4 ≤ k) : k*k ≤ 2^k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k = 3
      · subst k; decide
      have bound := ih (by omega)
      have lower := Nat.mul_le_mul_right k (by omega : 4 ≤ k)
      rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
      omega
  let k := 5*t+5
  have low := Nat.mul_le_mul_right k (show 5*t+2 ≤ k by unfold k; omega)
  rw [Nat.add_mul] at low
  refine ⟨k,Nat.le_trans ?_ (square k (by unfold k; omega))⟩
  rw [← Nat.mul_assoc,Nat.mul_add]
  have : 5*t ≤ k := by unfold k; omega
  omega

private theorem late_run (g : Star u v) (t A : Nat) :
    ∃ B, ∀ x, B < weight u v x → ∃ n, A ≤ n ∧ n%5=x%5 ∧ Run u v n t := by
  obtain ⟨N,safe⟩ := eventually_safe g
  obtain ⟨k,power⟩ := large_k t
  let H := t*(k+2)
  refine ⟨3*(A+N+5*H),?_⟩
  intro x high
  have lim := weight_le u v x
  have room : A+N+5*H ≤ x := by omega
  have big : 6*H ≤ weight u v ((x-5*H)+5*H) := by
    rw [Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨n,l,_,r,run⟩ := extract g (a := x-5*H) (fun y lo _ _ => safe y (by omega))
    big power (Nat.le_refl _)
  exact ⟨n,by omega,by omega,run⟩

theorem heavy_iff (g : Star u v) :
    ConePhase.Heavy u v r ↔ ∀ t A : Nat, ∃ n, A ≤ n ∧ n%5=r ∧ Run u v n t := by
  constructor
  · intro high t A
    obtain ⟨B,make⟩ := late_run g t A
    obtain ⟨x,d,up⟩ := high B
    obtain ⟨n,lo,res,run⟩ := make _ up
    exact ⟨n,lo,res.trans d,run⟩
  intro runs K
  obtain ⟨n,_,d,run⟩ := runs (K+1) 0
  exact ⟨n+5*(K+1),by omega,by rw [run _ (Nat.le_refl _)]; omega⟩

theorem unbounded_iff (g : Star u v) :
    Unbounded u v ↔ ∀ t A : Nat, ∃ n, A ≤ n ∧ Run u v n t := by
  constructor
  · intro high t A
    obtain ⟨B,make⟩ := late_run g t A
    obtain ⟨x,up⟩ := high B
    obtain ⟨n,lo,_,run⟩ := make _ up
    exact ⟨n,lo,run⟩
  intro runs K
  obtain ⟨n,_,run⟩ := runs (K+1) 0
  exact ⟨n+5*(K+1),by rw [run _ (Nat.le_refl _)]; omega⟩

theorem nonzero (g : Star u v) (hr : 0 < r)
    (runs : ∀ t A : Nat, ∃ n, A ≤ n ∧ n%5=r ∧ Run u v n t) :
    Pointwise u v ∧ ¬ ∃ c, PaperBound u v c :=
  ((heavy_iff g).mpr runs).intermediate g hr

/-- Explicit conversion for multiples of five. No onset is required. -/
theorem center_cap (g : Star u v) (power : 5*(t*(k+2)) ≤ 2^k)
    (gaps : ∀ a, 5 ∣ a → ∃ y, a < y ∧ y ≤ a+5*t ∧ Drop u v y)
    (hd : 5 ∣ x) : weight u v x < 6*(t*(k+2)) := by
  let H := t*(k+2)
  have cap : weight u v x ≤ x/5 := by
    apply Nat.le_of_not_gt
    intro big
    have miss := excludes g.pos.1 g.pos.2 (by unfold Star at g; omega)
      x 0 (x/5) (by omega) big
    exact miss (by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
  apply Nat.lt_of_not_ge
  intro high
  change 6*H ≤ _ at high
  let a := x-5*H
  have eq : a+5*H=x := by unfold a; omega
  have safe : ∀ y, a ≤ y → y ≤ a+5*H → y%5=a%5 → Safe u v y :=
    fun _ _ _ _ => .inl (by omega)
  obtain ⟨n,_,_,res,r⟩ := extract g safe (by rwa [eq]) power (Nat.le_refl _)
  have d : 5 ∣ n := by omega
  obtain ⟨y,lo,up,drop⟩ := gaps n d
  exact (run_iff g d).mp r y lo up drop

theorem bounded_centers_of_automatic {b : Nat} {f : Nat → Nat}
    (g : Star u v) (hb : 1 < b) (a : Complexity.Automatic b f)
    (read : ∀ n, Drop u v n ↔ f n = 0) :
    ∃ K, ∀ x, 5 ∣ x → weight u v x < K := by
  obtain ⟨W,all⟩ := automatic_gaps g hb a read
  obtain ⟨k,power⟩ := large_k W
  refine ⟨6*(W*(k+2)),fun x dx => center_cap g power ?_ dx⟩
  intro n _
  obtain ⟨y,lo,hi,d⟩ := all n
  exact ⟨y,lo,by omega,d⟩

end IMark.Long.OffsetGrid.Runs
