import IMark.Research.SlidingGrid

/-!
# A logarithmically weighted count of deficient windows

Rounding a heap down by a factor d can charge a single quotient at
most d times. Weighting by integer parts of reciprocals compensates
for this multiplicity. A single additive shift in the source weight
also pays for the displacement within the twelve tested windows.

The resulting denominator is twelve times the number of vertices of
the quotient triangle. In particular it grows quadratically with the
depth, not exponentially. All estimates are finite integer inequalities.
-/

namespace IMark.Long.SlidingGrid

open Density

variable {a n N i j k c u v d t B D K : Nat}

private theorem monotone {f g : Nat → Nat}
    (hs : ∀ m, a ≤ m → m < a+N → f m ≤ g m) : total f a N ≤ total g a N := by
  induction N generalizing a with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    rw [total,total]
    exact Nat.add_le_add (hs _ (by omega) (by omega))
      (ih (a := a+1) fun m hl hr => hs _ (by omega) (by omega))

private theorem subinterval (f : Nat → Nat) (ha : a ≤ n) (hl : n+N ≤ a+K) :
    total f n N ≤ total f a K := by
  rw [show K = (n-a)+(N+(a+K-n-N)) by omega,total_add,
    Nat.add_sub_of_le ha,total_add f n]
  omega

private theorem bound (f : Nat → Nat) (h : ∀ m, a ≤ m → m < a+N → f m ≤ K) :
    total f a N ≤ N*K := by
  induction N generalizing a with
  | zero => simp [total]
  | succ N ih =>
    rw [total,Nat.succ_mul,Nat.add_comm _ K]
    exact Nat.add_le_add (h _ (by omega) (by omega))
      (ih (a := a+1) fun m hl hr => h m (by omega) (by omega))

private theorem add_sum (f g : Nat → Nat) (a N : Nat) :
    total (fun n => f n + g n) a N = total f a N + total g a N := by
  induction N generalizing a with
  | zero => simp [total]
  | succ N ih => rw [total,ih,total,total];omega

private theorem block (f : Nat → Nat) (w : Nat → Nat)
    (hd : 0 < d) (hw : ∀ n, w n ≤ B/(n+12*D)) (he : d ≤ D) (ht : t < 12) (q : Nat) :
    total (fun n => w n * f (n/d+t)) (d*q) d ≤ B/(q+t+1) * f (q+t) := by
  have step : d*(q+t+1) ≤ d*q+12*D := by
    rw [Nat.add_assoc, Nat.mul_add]
    exact Nat.add_le_add (Nat.le_refl _) (by
      rw [Nat.mul_comm 12]
      exact Nat.mul_le_mul he (by omega))
  have small : d * (B/(d*(q+t+1))) ≤ B/(q+t+1) := by
    rw [Nat.mul_comm d (q+t+1), ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  apply Nat.le_trans _ (Nat.mul_le_mul_right (f (q+t)) small)
  rw [Nat.mul_assoc]
  apply bound
  intro n hl hr
  have hq : n/d = q := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.succ_mul,Nat.mul_comm q];omega)
    exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  rw [hq]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (hw _) (Nat.div_le_div_left (by omega)
    (Nat.mul_pos hd (by omega)))

private theorem charge (f w : Nat → Nat) (hd : 0 < d)
    (hw : ∀ n, w n ≤ B/(n+12*D)) (he : d ≤ D) (ht : t < 12) (N : Nat) :
    total (fun n => w n * f (n/d+t)) 0 N ≤
      total (fun x => B/(x+1) * f x) 0 (N+11) := by
  have grouped (Q : Nat) :
      total (fun n => w n * f (n/d+t)) 0 (d*Q) ≤
        total (fun x => B/(x+1) * f x) t Q := by
    induction Q with
    | zero => simp [total]
    | succ Q ih =>
      rw [Nat.mul_succ,total_add,total_add _ t Q 1]
      simp only [total,Nat.add_zero,Nat.zero_add,Nat.add_comm t Q]
      exact Nat.add_le_add ih (block f w hd hw he ht Q)
  apply Nat.le_trans (subinterval _ (Nat.le_refl 0)
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left N hd) 0))
  exact Nat.le_trans (grouped N) (subinterval _ (by omega) (by omega))

/-- A finite list of pairs (divisor, shift) covers every positive charge
by a positive target. The same estimate works for arbitrary such lists. -/
private theorem cover_cost (f w : Nat → Nat) (L : List (Nat × Nat))
    (hl : ∀ p ∈ L, 0 < p.1 ∧ p.1 ≤ D ∧ p.2 < 12)
    (hw : ∀ n, w n ≤ B/(n+12*D))
    (hc : ∀ n, 0 < w n → ∃ p ∈ L, 0 < f (n/p.1+p.2)) (N : Nat) :
    total w 0 N ≤ L.length * total (fun x => B/(x+1) * f x) 0 (N+11) := by
  induction L generalizing w with
  | nil =>
    have hall : ∀ n, w n = 0 := by
      intro n
      apply Nat.eq_zero_of_not_pos
      intro hn
      obtain ⟨_,hf,_⟩ := hc n hn
      cases hf
    simpa using bound w (a := 0) (N := N) (K := 0)
      (fun n _ _ => Nat.le_of_eq (hall n))
  | cons p L ih =>
    let rest := fun n => if f (n/p.1+p.2) = 0 then w n else 0
    obtain ⟨hd,he,ht⟩ := hl p List.mem_cons_self
    have paid := charge f w hd hw he ht N
    have remain := ih rest (fun z hz => hl _ (List.mem_cons_of_mem _ hz))
      (by intro n;unfold rest;split;exact hw n;exact Nat.zero_le _)
      (by
        intro n hn
        unfold rest at hn
        split at hn
        · rename_i hz
          obtain ⟨z,hz',h₁⟩ := hc n hn
          rcases List.mem_cons.mp hz' with rfl|h
          · omega
          exact ⟨z,h,h₁⟩
        omega)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans _ (Nat.add_le_add paid remain)
    rw [← add_sum]
    apply monotone
    intro n _ _
    unfold rest
    split
    · omega
    · exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)

private def divisors : Nat → List Nat
  | 0 => [1]
  | k+1 => (List.range (k+2)).map (fun i => 2^i) ++ (divisors k).map (3*·)

private theorem divisor_mem : d ∈ divisors k ↔ ∃ i j, i+j ≤ k ∧ d = 2^i*3^j := by
  induction k generalizing d with
  | zero =>
    constructor
    · intro h
      exact ⟨0,0,by decide,by simpa [divisors] using h⟩
    rintro ⟨i,j,h,rfl⟩
    simp [divisors,show i=0 by omega,show j=0 by omega]
  | succ k ih =>
    rw [divisors,List.mem_append]
    constructor
    · rintro (h|h)
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        exact ⟨i,0,by have := List.mem_range.mp hi;omega,by simp⟩
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,j,hij,rfl⟩ := ih.mp hd
      exact ⟨i,j+1,by omega,by rw [Nat.pow_succ];ac_rfl⟩
    rintro ⟨i,j,hij,rfl⟩
    cases j with
    | zero =>
      exact .inl (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by simp⟩)
    | succ j =>
      exact .inr (List.mem_map.mpr ⟨_,ih.mpr ⟨i,j,by omega,rfl⟩,
        by rw [Nat.pow_succ];ac_rfl⟩)

private def places (k : Nat) :=
  (divisors k).flatMap fun d => (List.range 12).map fun t => (d,t)

private theorem places_size (k : Nat) : (places k).length = 6*(k+1)*(k+2) := by
  have stage (k : Nat) : 2*(divisors k).length = (k+1)*(k+2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [divisors,List.length_append,List.length_map,List.length_range]
      rw [Nat.mul_add (k+1+1) (k+1) 2, Nat.mul_comm (k+1+1) (k+1),
        show k+1+1 = k+2 by omega]
      omega
  have flat (l : List Nat) :
      (l.flatMap fun d => (List.range 12).map fun t => (d,t)).length = 12*l.length := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
        List.length_cons,ih]
      omega
  rw [places,flat, Nat.mul_assoc 6, ← stage]
  omega

private theorem places_ok (k : Nat) (p : Nat × Nat) (hp : p ∈ places k) :
    0 < p.1 ∧ p.1 ≤ 3^k ∧ p.2 < 12 := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  obtain ⟨i,j,hij,rfl⟩ := divisor_mem.mp hd
  refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)), ?_,
    List.mem_range.mp ht⟩
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) hij)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

/-- A five-heap window that does not attain the maximum of two zeros. -/
def deficient (u v x : Nat) : Nat := if window u v x < 2 then 1 else 0

private theorem pays (h : Row u v) (hc : PaperBound u v c)
    (hk : c + (if u = 1 then 44 else 35) ≤ 15*2^k) (n : Nat) :
    ∃ p ∈ places k, 0 < deficient u v (n/p.1+p.2) := by
  obtain ⟨i,j,hij,t,ht,hf⟩ := cover h hc hk n
  refine ⟨(2^i*3^j,t),List.mem_flatMap.mpr ⟨_,divisor_mem.mpr ⟨i,j,hij,rfl⟩,
    List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩⟩,?_⟩
  rw [Nat.div_div_eq_div_mul] at hf
  simp [deficient,hf]

/-- Uniform convergence forces a reciprocal-weighted frequency at least
the reciprocal of 6(k+1)(k+2), apart from the displayed finite shifts. -/
theorem weighted (h : Row u v) (hc : PaperBound u v c)
    (hk : c + (if u = 1 then 44 else 35) ≤ 15*2^k) (B N : Nat) :
    total (fun n => B/(n+12*3^k)) 0 N ≤
      6*(k+1)*(k+2) * total (fun x => B/(x+1)*deficient u v x) 0 (N+11) := by
  rw [← places_size]
  exact cover_cost _ _ _ (places_ok k) (fun _ => Nat.le_refl _) (fun n _ => pays h hc hk n) N

theorem no_uniform_of_few (h : Row u v)
    (hf : ∀ k : Nat, ∃ B N : Nat,
      6*(k+1)*(k+2) * total (fun x => B/(x+1)*deficient u v x) 0 (N+11) <
        total (fun n => B/(n+12*3^k)) 0 N) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨B,N,he⟩ := hf (c+44)
  apply Nat.not_lt_of_ge (weighted h hc (k := c+44) _ B N) he
  have := Nat.lt_pow_self (by decide : 1 < 2) (n := c+44)
  split <;> omega

/-! ## Consequences for the actual zero count -/

private def wt (B x : Nat) := B/(x+1)

/-- Integer harmonic mass, the sum of floor(B/j) for 1 ≤ j ≤ B. -/
def mass (B : Nat) := total (wt B) 0 B

/-- Harmonic mass on the losing heaps, with heap x weighted by floor(B/(x+1)). -/
def zeroMass (u v B : Nat) := total (fun x => wt B x * mark u v x) 0 B

private theorem translated (f : Nat → Nat) (a N t : Nat) :
    total (fun n => f (n+t)) a N = total f (a+t) N := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih => rw [total,ih,total,show a+1+t = a+t+1 by omega]

private theorem mul_sum (f : Nat → Nat) (a N b : Nat) :
    total (fun n => b * f n) a N = b * total f a N := by
  induction N generalizing a with
  | zero => simp [total]
  | succ N ih => rw [total,ih,total,Nat.mul_add]

private theorem initial (h : Row u v) (ht : t < 5) : count u v 0 t ≤ min t 2 := by
  rw [Nat.le_min]
  constructor
  · have hm : ∀ x, mark u v x ≤ 1 := by intro x;unfold mark;split <;> omega
    simpa [count] using bound (mark u v) (a := 0) (N := t) (K := 1)
      (fun x _ _ => hm x)
  exact Nat.le_trans (subinterval (mark u v) (Nat.le_refl 0) (show 0+t ≤ 0+5 by omega))
    (window_info h 0).1

private theorem shifted_zeros (h : Row u v) (B : Nat) (ht : t < 5) :
    zeroMass u v B ≤
      total (fun x => wt B x * mark u v (x+t)) 0 (B+11) + B * min t 2 := by
  let f := fun x => wt B x * mark u v x
  have early : total f 0 t ≤ B * min t 2 := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left B (initial h ht))
    rw [count, ← mul_sum]
    apply monotone
    exact fun x _ _ => Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have late : total f t (B+11) ≤ total (fun x => wt B x * mark u v (x+t)) 0 (B+11) := by
    rw [← Nat.zero_add t,← translated]
    apply monotone
    intro x _ _
    simp only [Nat.zero_add]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_left (by omega) (by omega))
  apply Nat.le_trans (subinterval f (Nat.le_refl 0)
    (show 0+B ≤ 0+(t+(B+11)) by omega))
  rw [total_add,Nat.zero_add,Nat.add_comm]
  exact Nat.add_le_add late early

private theorem paid_windows (h : Row u v) (B : Nat) :
    5 * zeroMass u v B +
      total (fun x => wt B x * deficient u v x) 0 (B+11) ≤ 2 * mass B + 7 * B := by
  let f := fun t x => wt B x * mark u v (x+t)
  let g := fun x => wt B x * deficient u v x
  have cap : total (fun x => f 0 x + f 1 x + f 2 x + f 3 x + f 4 x + g x)
      0 (B+11) ≤ 2 * mass B := by
    have hh : total (wt B) 0 (B+11) = mass B := by
      have ht : total (wt B) (0+B) 11 ≤ 11*0 := bound _ (by
        intro x hl _;exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega)))
      rw [total_add,mass];omega
    rw [← hh,← mul_sum]
    apply monotone
    intro x _ _
    unfold f g
    rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,
      Nat.mul_comm 2]
    apply Nat.mul_le_mul_left
    have hw := (window_info h x).1
    unfold deficient
    split <;> rename_i hx <;> simp only [window,count,total,Nat.add_assoc,
      Nat.add_zero,Nat.reduceAdd] at hw hx ⊢ <;> omega
  simp only [add_sum] at cap
  have h₀ := shifted_zeros h B (by decide : 0 < 5)
  have h₁ := shifted_zeros h B (by decide : 1 < 5)
  have h₂ := shifted_zeros h B (by decide : 2 < 5)
  have h₃ := shifted_zeros h B (by decide : 3 < 5)
  have h₄ := shifted_zeros h B (by decide : 4 < 5)
  dsimp only [f,g] at cap
  simp only [show min 0 2 = (0 : Nat) by decide, show min 1 2 = (1 : Nat) by decide,
    show min 2 2 = (2 : Nat) by decide, show min 3 2 = (2 : Nat) by decide,
    show min 4 2 = (2 : Nat) by decide,Nat.mul_zero,Nat.mul_one] at h₀ h₁ h₂ h₃ h₄
  omega

private theorem dyadic_upper (B r : Nat) :
    total (wt B) 0 (2^r-1) ≤ r*B := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, show 2^r*2-1 = (2^r-1)+2^r by omega,total_add,Nat.succ_mul]
    apply Nat.add_le_add ih
    apply Nat.le_trans _ (Nat.mul_div_le B (2^r))
    apply bound
    exact fun x hl _ => Nat.div_le_div_left (by omega) hp

private theorem moved (B k : Nat) :
    mass B ≤ total (fun n => B/(n+12*3^k)) 0 B + (4+2*k)*B := by
  let s := 12*3^k-1
  have hs : s+1 = 12*3^k := by
    have : 0 < 3^k := Nat.pow_pos (by decide)
    unfold s; omega
  have hsize : s ≤ 2^(4+2*k)-1 := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)) 1
  have first := Nat.le_trans (subinterval (wt B) (Nat.le_refl 0)
    (Nat.add_le_add_left hsize 0)) (dyadic_upper B (4+2*k))
  have last : total (wt B) (0+s) B = total (fun n => B/(n+12*3^k)) 0 B := by
    rw [← translated]
    simp only [wt,Nat.add_assoc,hs]
  apply Nat.le_trans (subinterval (wt B) (Nat.le_refl 0) (show 0+B ≤ 0+(s+B) by omega))
  rw [total_add,last]; omega

/-- Twelve tests per vertex, counting the triangle including its top. -/
def tests (k : Nat) := 6*(k+1)*(k+2)

/-- A quantitative gap below two fifths in logarithmically weighted
zero density. The additive error is linear in B for every fixed k. -/
theorem log_gap (h : Row u v) (hc : PaperBound u v c)
    (hk : c + (if u = 1 then 44 else 35) ≤ 15*2^k) (B : Nat) :
    5*tests k*zeroMass u v B + mass B ≤
      2*tests k*mass B + (7*tests k+4+2*k)*B := by
  have hp := Nat.mul_le_mul_left (tests k) (paid_windows h B)
  have hw : total (fun n => B/(n+12*3^k)) 0 B ≤
      tests k * total (fun x => wt B x * deficient u v x) 0 (B+11) := weighted h hc hk B B
  have hm := moved B k
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc (tests k) 5,← Nat.mul_assoc (tests k) 2,
    ← Nat.mul_assoc (tests k) 7,Nat.mul_comm (tests k) 5,Nat.mul_comm (tests k) 2,
    Nat.mul_comm (tests k) 7] at hp
  rw [show 7*tests k+4+2*k = 7*tests k+(4+2*k) by omega, Nat.add_mul]
  omega

private theorem dyadic_lower (B r : Nat) (hr : 2^r ≤ B) :
    r*B ≤ 4*total (wt B) 0 (2^r-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ] at hr ⊢
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    have hq : 1 ≤ B/(2^r*2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have he : B < (B/(2^r*2)+1)*(2^r*2) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    have hb : B ≤ 4*(2^r*(B/(2^r*2))) := by
      have hx := Nat.mul_le_mul_right (2^r*2)
        (show B/(2^r*2)+1 ≤ 2*(B/(2^r*2)) by omega)
      apply Nat.le_trans (Nat.le_of_lt he) (Nat.le_trans hx _)
      rw [show 4 = 2*2 by decide]
      exact Nat.le_of_eq (by ac_rfl)
    rw [show 2^r*2-1 = (2^r-1)+2^r by omega,total_add,Nat.mul_add,Nat.succ_mul]
    apply Nat.add_le_add (ih (by omega))
    apply Nat.le_trans hb
    apply Nat.mul_le_mul_left
    have go (a n : Nat) (ha : a+n ≤ 2^r*2) :
        n * (B/(2^r*2)) ≤ total (wt B) a n := by
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul,Nat.add_comm,total]
        exact Nat.add_le_add (Nat.div_le_div_left (by omega) (by omega))
          (ih (a+1) (by omega))
    exact go _ _ (by omega)

theorem mass_lower (hr : 2^k ≤ B) : k*B ≤ 4*mass B :=
  Nat.le_trans (dyadic_lower _ _ hr) (Nat.mul_le_mul_left _
    (subinterval _ (Nat.le_refl 0) (by omega)))

/-- An explicit threshold beyond which even half the limiting density
gap is guaranteed, without an additive error. -/
theorem eventual_gap (h : Row u v) (hc : PaperBound u v c)
    (hk : c + (if u = 1 then 44 else 35) ≤ 15*2^k)
    (hb : 2^(8*(7*tests k+4+2*k)) ≤ B) :
    10*tests k*zeroMass u v B + mass B ≤ 4*tests k*mass B := by
  have h₁ := log_gap h hc hk B
  have h₂ := mass_lower hb
  rw [Nat.mul_assoc 8] at h₂
  rw [show 10*tests k*zeroMass u v B = 2*(5*tests k*zeroMass u v B) by
    rw [← Nat.mul_assoc,← Nat.mul_assoc],
    show 4*tests k*mass B = 2*(2*tests k*mass B) by
      rw [← Nat.mul_assoc,← Nat.mul_assoc]]
  omega

/-! ## An ordinary count on a bounded set of scales -/

private theorem constant (a N t : Nat) : total (fun _ => t) a N = N*t := by
  induction N generalizing a with
  | zero => simp [total]
  | succ N ih => rw [total,ih,Nat.succ_mul,Nat.add_comm]

private theorem item {α : Type} (g : α → Nat) (L : List α) (x : α) (hx : x ∈ L) :
    g x ≤ (L.map g).sum := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem pigeon {α : Type} (F : α → Nat → Nat) (L : List α)
    (hs : ∀ n, ∃ p ∈ L, 0 < F p n) (a : Nat) (hN : 0 < N) :
    ∃ p ∈ L, N ≤ L.length * total (F p) a N := by
  apply Classical.byContradiction
  intro no
  let all := fun (l : List α) (n : Nat) => (l.map (fun p => F p n)).sum
  have covers : N ≤ total (all L) a N := by
    conv => lhs; rw [← Nat.mul_one N,← constant a]
    apply monotone
    intro n _ _
    obtain ⟨p,hp,hz⟩ := hs n
    exact Nat.le_trans hz (item (fun p => F p n) L p hp)
  have small (l : List α) (hl : l ⊆ L) :
      L.length * total (all l) a N ≤ l.length * (N-1) := by
    induction l with
    | nil => simp [all,constant]
    | cons p l ih =>
      have hp : p ∈ L := hl List.mem_cons_self
      have he : L.length * total (F p) a N < N :=
        Nat.lt_of_not_le (fun h => no ⟨p,hp,h⟩)
      have hsum : all (p::l) = fun n => F p n + all l n := by
        funext n; simp [all]
      rw [hsum,add_sum,Nat.mul_add,List.length_cons,Nat.succ_mul]
      have := ih fun _ hn => hl (List.mem_cons_of_mem p hn)
      omega
  have hu := Nat.le_trans (Nat.mul_le_mul_left L.length covers) (small L (fun _ h => h))
  obtain ⟨_,hp,_⟩ := hs 0
  exact Nat.not_lt_of_ge hu
    (Nat.mul_lt_mul_of_pos_left (by omega) (List.length_pos_of_mem hp))

private theorem grouped (f : Nat → Nat) (hd : 0 < d) (a N t : Nat) :
    total (fun n => f (n/d+t)) (d*a) (d*N) = d * total f (a+t) N := by
  induction N generalizing a with
  | zero => simp [total]
  | succ N ih =>
    have he : total (fun n => f (n/d+t)) (d*a) d = d * f (a+t) := by
      rw [← constant (d*a) d (f (a+t))]
      have same (n : Nat) (hl : d*a ≤ n) (hr : n < d*a+d) : n/d = a := by
        apply Nat.le_antisymm
        · apply Nat.le_of_lt_succ
          exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.succ_mul,Nat.mul_comm a];omega)
        exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
      apply Nat.le_antisymm <;> apply monotone <;> intro n hl hr <;>
        rw [same n hl hr] <;> exact Nat.le_refl _
    rw [Nat.mul_succ d N,Nat.add_comm (d*N),total_add,he,← Nat.mul_succ d a,
      ih,total,Nat.mul_add,show a+1+t = a+t+1 by omega]

private theorem local_deficit (h : Row u v) (a N : Nat) (ht : t < 12) :
    5 * count u v a N + total (deficient u v) (a+t) N ≤ 2*N+29 := by
  have hl := subinterval (mark u v) (Nat.le_refl a) (show a+N ≤ a+(N+11) by omega)
  have hr := subinterval (deficient u v) (show a ≤ a+t by omega)
    (show a+t+N ≤ a+(N+11) by omega)
  have hw : total (window u v) a (N+11) + total (deficient u v) a (N+11) ≤
      (N+11)*2 := by
    rw [← add_sum]
    apply bound
    intro x _ _
    have := (window_info h x).1
    unfold deficient
    split <;> omega
  have he := initial_loss h a (N+11)
  unfold count at he ⊢
  omega

private theorem scaled_factor (hij : i+j ≤ k) :
    ∃ q, 0 < q ∧ q * (2^i*3^j) = 6^k ∧ 2^k ≤ q ∧ q ≤ 6^k := by
  have hd : 2^i*3^j ∣ 6^k := by
    rw [show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  obtain ⟨q,hq⟩ := hd
  have hp : 0 < 6^k := Nat.pow_pos (by decide)
  have hq' : 0 < q := Nat.pos_of_ne_zero fun e => by rw [e,Nat.mul_zero] at hq;omega
  have h₁ : 2^i*3^j ≤ 3^k := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) hij)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  refine ⟨q,hq',by rw [Nat.mul_comm];exact hq.symm,?_,Nat.le_of_dvd hp
    ⟨_,by rw [Nat.mul_comm];exact hq⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^k from Nat.pow_pos (by decide))
  rw [← Nat.mul_pow,show 3*2 = 6 by decide,hq]
  exact Nat.mul_le_mul_right _ h₁

/-- For every base interval [a,a+N), one of finitely many dilations has
a density gap of order 1/k², with an absolute endpoint error. This uses
ordinary zero counts and the scale is the same at both endpoints. -/
theorem scale_gap (h : Row u v) (hc : PaperBound u v c)
    (hk : c + (if u = 1 then 44 else 35) ≤ 15*2^k) (a : Nat) (hN : 0 < N) :
    ∃ i j q, i+j ≤ k ∧ q * (2^i*3^j) = 6^k ∧ 2^k ≤ q ∧ q ≤ 6^k ∧
      5*tests k*count u v (q*a) (q*N) + q*N ≤ 2*tests k*(q*N) + 29*tests k := by
  let F := fun p : Nat × Nat => fun n => deficient u v (n/p.1+p.2)
  obtain ⟨p,hp,hcount⟩ := pigeon F (places k) (pays h hc hk) (6^k*a)
    (Nat.mul_pos (show 0 < 6^k from Nat.pow_pos (by decide)) hN)
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  obtain ⟨i,j,hij,rfl⟩ := divisor_mem.mp hd
  obtain ⟨q,_,he,hl,hr⟩ := scaled_factor hij
  refine ⟨i,j,q,hij,he,hl,hr,?_⟩
  have hd' : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hc' : 6^k = (2^i*3^j)*q := by rw [Nat.mul_comm];exact he.symm
  dsimp only [F] at hcount
  rw [hc',Nat.mul_assoc _ q N,Nat.mul_assoc _ q a,grouped _ hd',
    places_size,Nat.mul_left_comm _ (2^i*3^j)] at hcount
  have hx := Nat.le_of_mul_le_mul_left hcount hd'
  have hu := Nat.mul_le_mul_left (tests k)
    (local_deficit h (q*a) (q*N) (List.mem_range.mp ht))
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc (tests k) 5,← Nat.mul_assoc (tests k) 2,
    Nat.mul_comm (tests k) 5,Nat.mul_comm (tests k) 2,Nat.mul_comm (tests k) 29] at hu
  change q*N ≤ tests k * _ at hx
  omega

/-- Arbitrarily long ordinary prefixes realize the same estimate. -/
theorem prefix_gap (h : Row u v) (hc : PaperBound u v c)
    (hk : c + (if u = 1 then 44 else 35) ≤ 15*2^k) (M : Nat) :
    ∃ L, M ≤ L ∧ L ≤ 6^k*(M+1) ∧
      5*tests k*count u v 0 L + L ≤ 2*tests k*L + 29*tests k := by
  obtain ⟨_,_,q,_,_,hl,hr,he⟩ := scale_gap h hc hk 0 (show 0 < M+1 by omega)
  rw [Nat.mul_zero] at he
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  exact ⟨q*(M+1),Nat.le_trans (by omega : M ≤ M+1) (Nat.le_mul_of_pos_left _ (by omega)),
    Nat.mul_le_mul_right _ hr,he⟩

end IMark.Long.SlidingGrid
