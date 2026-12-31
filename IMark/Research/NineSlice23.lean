import IMark.Research.RankRays
import IMark.Research.Later14
import IMark.Research.ComplexityMultiples

/-!
# The ninth subsequence detects the absence of tail zeros at multiples of five

For the (2,3) game the outcome on the multiples of nine is ultimately
periodic precisely when all sufficiently large multiples of five have
positive value. In this case the ninth subsequence is eventually given by
the canonical pattern, while the entire zero indicator is aperiodic.

The converse uses only a short list of exact implications at positions
near m, m/2, 2m and 3m. Their instances were located by SAT search and
are checked propositionally in Lean.
-/

namespace IMark.Long.NineSlice23

open Later Rays Waves23 MultipleDensity Grid

variable {b k n m T : Nat}

def Standard (x : Nat) : Prop :=
  value 2 3 x = 0 ↔ x%5 = 2 ∨ x%5 = 3

/-- Only the multiples of nine in this window need to be standard. -/
def Near (m : Nat) : Prop :=
  ∀ x, m ≤ 2*x+1 → x ≤ 3*m+3 → 9 ∣ x → Standard x

private theorem hit {m : Nat} (h : Near m) (k a b : Nat)
    (hlo : m ≤ 2*(a*k+b)+1) (hhi : a*k+b ≤ 3*m+3)
    (hd : 9 ∣ a*k+b) (hp : (a*k+b)%5 = 2 ∨ (a*k+b)%5 = 3) :
    P 2 3 k a b := (h _ hlo hhi hd).mpr hp

private theorem miss {m : Nat} (h : Near m) (k a b : Nat)
    (hlo : m ≤ 2*(a*k+b)+1) (hhi : a*k+b ≤ 3*m+3)
    (hd : 9 ∣ a*k+b) (hp : ¬ ((a*k+b)%5 = 2 ∨ (a*k+b)%5 = 3)) :
    ¬ P 2 3 k a b := fun z => hp ((h _ hlo hhi hd).mp z)

private theorem case45_15 (k : Nat) (h : Near (45*k+15)) (z : P 2 3 k 45 15) : False := by
  have := hit h k 45 18 (by omega) (by omega) (by omega) (by omega)
  have := sv 2 3 k 45 15 (by decide)
  grind only

private theorem case45_20 (k : Nat) (h : Near (45*k+20)) (z : P 2 3 k 45 20) : False := by
  have := hit h k 45 18 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 45 18 (by decide)
  grind only

private theorem case45_25 (k : Nat) (h : Near (45*k+25)) (z : P 2 3 k 45 25) : False := by
  have := hit h k 45 27 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 45 25 (by decide)
  grind only

private theorem case45_30 (k : Nat) (h : Near (45*k+30)) (z : P 2 3 k 45 30) : False := by
  have := hit h k 45 27 (by omega) (by omega) (by omega) (by omega)
  have := sv 2 3 k 45 27 (by decide)
  grind only

private theorem case90_5 (k : Nat) (h : Near (90*k+5)) (z : P 2 3 k 90 5) : False := by
  have := sv 2 3 k 45 5 (by decide)
  have := su 2 3 k 30 3 (by decide)
  have := su 2 3 k 90 5 (by decide)
  have := sv 2 3 k 90 5 (by decide)
  have := miss h k 90 9 (by omega) (by omega) (by omega) (by omega)
  have := r3 2 3 k 90 9 (by decide)
  have := r2 2 3 k 90 10 (by decide)
  have := r1 2 3 k 90 11 (by decide)
  have := su 2 3 k 90 10 (by decide)
  have := su 2 3 k 90 11 (by decide)
  have := sv 2 3 k 90 11 (by decide)
  have := r3 2 3 k 90 15 (by decide)
  have := r2 2 3 k 90 16 (by decide)
  have := hit h k 90 18 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 90 16 (by decide)
  have := sv 2 3 k 90 15 (by decide)
  have := hit h k 270 18 (by omega) (by omega) (by omega) (by omega)
  have := d3 2 3 k 90 6 (by decide)
  grind only

private theorem case90_10 (k : Nat) (h : Near (90*k+10)) (z : P 2 3 k 90 10) : False := by
  have := su 2 3 k 30 3 (by decide)
  have := miss h k 90 9 (by omega) (by omega) (by omega) (by omega)
  have := r3 2 3 k 90 9 (by decide)
  have := su 2 3 k 90 8 (by decide)
  have := sv 2 3 k 90 7 (by decide)
  have := r1 2 3 k 90 11 (by decide)
  have := su 2 3 k 90 10 (by decide)
  have := su 2 3 k 90 11 (by decide)
  have := r3 2 3 k 90 15 (by decide)
  have := hit h k 90 18 (by omega) (by omega) (by omega) (by omega)
  have := sv 2 3 k 90 15 (by decide)
  have := hit h k 270 18 (by omega) (by omega) (by omega) (by omega)
  have := d3 2 3 k 90 6 (by decide)
  grind only

private theorem case90_35 (k : Nat) (h : Near (90*k+35)) (z : P 2 3 k 90 35) : False := by
  have := hit h k 45 18 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 45 16 (by decide)
  have := hit h k 90 27 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 90 27 (by decide)
  have := sv 2 3 k 90 27 (by decide)
  have := r2 2 3 k 90 32 (by decide)
  have := sv 2 3 k 90 32 (by decide)
  grind only

private theorem case90_40 (k : Nat) (h : Near (90*k+40)) (z : P 2 3 k 90 40) : False := by
  have := su 2 3 k 30 13 (by decide)
  have := miss h k 90 36 (by omega) (by omega) (by omega) (by omega)
  have := r3 2 3 k 90 39 (by decide)
  have := sv 2 3 k 90 37 (by decide)
  have := su 2 3 k 90 40 (by decide)
  have := sv 2 3 k 90 40 (by decide)
  have := miss h k 90 45 (by omega) (by omega) (by omega) (by omega)
  have := r3 2 3 k 90 45 (by decide)
  have := hit h k 270 117 (by omega) (by omega) (by omega) (by omega)
  have := d3 2 3 k 90 39 (by decide)
  grind only

private theorem case90_50 (k : Nat) (h : Near (90*k+50)) (z : P 2 3 k 90 50) : False := by
  have := miss h k 90 45 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 90 44 (by decide)
  have := r1 2 3 k 90 47 (by decide)
  have := r1 2 3 k 90 49 (by decide)
  have := sv 2 3 k 90 47 (by decide)
  have := sv 2 3 k 90 50 (by decide)
  have := d2 2 3 k 90 49 (by decide)
  have := miss h k 180 99 (by omega) (by omega) (by omega) (by omega)
  have := r1 2 3 k 180 101 (by decide)
  have := su 2 3 k 180 101 (by decide)
  have := sv 2 3 k 180 101 (by decide)
  have := r2 2 3 k 180 106 (by decide)
  have := hit h k 180 108 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 180 106 (by decide)
  grind only

private theorem case90_55 (k : Nat) (h : Near (90*k+55)) (z : P 2 3 k 90 55) : False := by
  have := hit h k 45 27 (by omega) (by omega) (by omega) (by omega)
  have := sv 2 3 k 45 27 (by decide)
  have := sv 2 3 k 30 17 (by decide)
  have := su 2 3 k 90 48 (by decide)
  have := r3 2 3 k 90 51 (by decide)
  have := r1 2 3 k 90 53 (by decide)
  have := su 2 3 k 90 53 (by decide)
  have := su 2 3 k 90 55 (by decide)
  have := sv 2 3 k 90 55 (by decide)
  have := r6 2 3 k 90 60 (by decide)
  have := hit h k 90 63 (by omega) (by omega) (by omega) (by omega)
  have := sv 2 3 k 90 60 (by decide)
  have := hit h k 270 153 (by omega) (by omega) (by omega) (by omega)
  have := d3 2 3 k 90 51 (by decide)
  have := d2 2 3 k 90 49 (by decide)
  have := miss h k 180 99 (by omega) (by omega) (by omega) (by omega)
  have := r1 2 3 k 180 101 (by decide)
  have := su 2 3 k 180 101 (by decide)
  have := sv 2 3 k 180 101 (by decide)
  have := r2 2 3 k 180 106 (by decide)
  have := hit h k 180 108 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 180 106 (by decide)
  grind only

private theorem case90_80 (k : Nat) (h : Near (90*k+80)) (z : P 2 3 k 90 80) : False := by
  have := hit h k 90 72 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 90 72 (by decide)
  have := sv 2 3 k 90 72 (by decide)
  have := r1 2 3 k 90 77 (by decide)
  have := sv 2 3 k 90 77 (by decide)
  grind only

private theorem case90_85 (k : Nat) (h : Near (90*k+85)) (z : P 2 3 k 90 85) : False := by
  have := hit h k 90 72 (by omega) (by omega) (by omega) (by omega)
  have := su 2 3 k 90 72 (by decide)
  have := sv 2 3 k 90 72 (by decide)
  have := r1 2 3 k 90 77 (by decide)
  have := sv 2 3 k 90 77 (by decide)
  have := miss h k 90 81 (by omega) (by omega) (by omega) (by omega)
  have := r1 2 3 k 90 83 (by decide)
  have := su 2 3 k 90 83 (by decide)
  grind only

theorem local_test (hd : 5 ∣ m) (h : Near m) : value 2 3 m ≠ 0 := by
  intro z
  by_cases h9 : 9 ∣ m
  · have := (h m (by omega) (by omega) h9).mp z
    omega
  have cases_m : m%45 = 15 ∨
      m%45 = 20 ∨
      m%45 = 25 ∨
      m%45 = 30 ∨
      m%90 = 5 ∨
      m%90 = 10 ∨
      m%90 = 35 ∨
      m%90 = 40 ∨
      m%90 = 50 ∨
      m%90 = 55 ∨
      m%90 = 80 ∨
      m%90 = 85 := by omega
  rcases cases_m with hres|hres|hres|hres|hres|hres|hres|hres|hres|hres|hres|hres
  · have e : m = 45*(m/45)+15 := by omega
    rw [e] at h z
    exact case45_15 _ h z
  · have e : m = 45*(m/45)+20 := by omega
    rw [e] at h z
    exact case45_20 _ h z
  · have e : m = 45*(m/45)+25 := by omega
    rw [e] at h z
    exact case45_25 _ h z
  · have e : m = 45*(m/45)+30 := by omega
    rw [e] at h z
    exact case45_30 _ h z
  · have e : m = 90*(m/90)+5 := by omega
    rw [e] at h z
    exact case90_5 _ h z
  · have e : m = 90*(m/90)+10 := by omega
    rw [e] at h z
    exact case90_10 _ h z
  · have e : m = 90*(m/90)+35 := by omega
    rw [e] at h z
    exact case90_35 _ h z
  · have e : m = 90*(m/90)+40 := by omega
    rw [e] at h z
    exact case90_40 _ h z
  · have e : m = 90*(m/90)+50 := by omega
    rw [e] at h z
    exact case90_50 _ h z
  · have e : m = 90*(m/90)+55 := by omega
    rw [e] at h z
    exact case90_55 _ h z
  · have e : m = 90*(m/90)+80 := by omega
    rw [e] at h z
    exact case90_80 _ h z
  · have e : m = 90*(m/90)+85 := by omega
    rw [e] at h z
    exact case90_85 _ h z

/-- The eventual absolute formula along every ninth heap. -/
def Ninth : Prop := ∃ N, ∀ x, N ≤ x → 9 ∣ x → Standard x

theorem noFive_of_ninth (h : Ninth) : NoFive := by
  obtain ⟨N,hN⟩ := h
  refine ⟨2*N+1, ?_⟩
  intro m hm hd
  apply local_test hd
  intro x hx _ h9
  exact hN _ (by omega) h9

/-! ## From the ray description to the exact ninth subsequence -/

private theorem event_nine (h : Law b) (hn : 3*b ≤ n) (e : event n) : 9 ∣ n := by
  obtain ⟨_, e'⟩ := (h.even n (by omega)).mp e
  have := ((h.even (n/3) (by omega)).mp e').1
  omega

private theorem left_mod (h : Law b) (hn : 6*b+1 ≤ n) (l : L (5*n)) :
    n%9 = 0 ∨ n%9 = 1 := by
  by_cases even : 2 ∣ n
  · have e : event (n/2) := by
      unfold event
      rwa [show 10*(n/2) = 5*n by omega]
    have := event_nine h (by omega) e
    omega
  · rw [show 5*n = 10*(n/2)+5 by omega] at l
    have e := ((h.odd (n/2) (by omega)).mp l).1
    have := event_nine h (by omega) e
    omega

private theorem right_mod (h : Law b) (hn : 12*b+2 ≤ n) (r : R (5*n)) :
    n%9 = 0 ∨ n%9 = 2 := by
  obtain ⟨_,l⟩ := (h.right n (by omega)).mp r
  have := left_mod h (by omega) l
  omega

private theorem standard_block (h : Law b) (hn : 36*b+6 ≤ n)
    (hm : 5*n ≤ m) (hm' : m < 5*n+5) (hd : 9 ∣ m) : Standard m := by
  unfold Standard
  have cases_m : m = 5*n ∨ m = 5*n+1 ∨ m = 5*n+2 ∨ m = 5*n+3 ∨ m = 5*n+4 := by omega
  rcases cases_m with rfl|rfl|rfl|rfl|rfl
  · exact iff_of_false (h.center _ (by omega)) (by omega)
  · refine iff_of_false ?_ (by omega)
    intro z
    have := right_mod h (n := n) (by omega) z
    omega
  · refine iff_of_true ((h.two n (by omega)).mpr ?_) (by omega)
    refine ⟨fun l => ?_, fun _ r => ?_, fun _ l => ?_⟩
    · have := left_mod h (by omega) l
      omega
    · have := right_mod h (by omega) r
      omega
    · have := left_mod h (by omega) l
      omega
  · refine iff_of_true ((h.three n (by omega)).mpr ?_) (by omega)
    refine ⟨fun r => ?_, fun _ l => ?_, fun _ r => ?_⟩
    · have := right_mod h (by omega) r
      omega
    · have := left_mod h (by omega) l
      omega
    · have := right_mod h (by omega) r
      omega
  · refine iff_of_false ?_ (by omega)
    intro z
    have l : L (5*(n+1)) := by
      change value 2 3 (5*(n+1)-1) = 0
      rwa [show 5*(n+1)-1 = 5*n+4 by omega]
    have := left_mod h (by omega) l
    omega

theorem ninth_of_noFive (h : NoFive) : Ninth := by
  obtain ⟨b,hb⟩ := classify h
  refine ⟨180*b+30, ?_⟩
  intro m hm hd
  exact standard_block (n := m/5) hb (by omega) (by omega) (by omega) hd

theorem ninth_iff : Ninth ↔ NoFive := ⟨noFive_of_ninth, ninth_of_noFive⟩


/-! ## An arbitrary eventual period on a progression of multiples -/

private theorem clear_product {u v X : Nat}
    (hx : ∀ r, 0 < r → value u v (X*r) ≠ 0)
    (w : Nat) (hw : 0 < w) (k : Nat) : Clear u v (X*(w*6^k)) k := by
  intro i j hij
  have hdiv : 2^i * 3^j ∣ 6^k := by
    rw [show (6:Nat) = 2*3 by decide, Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
  obtain ⟨q, hq⟩ := hdiv
  have hpos : 0 < q := by
    apply Classical.byContradiction
    intro bad
    rw [show q = 0 by omega, Nat.mul_zero] at hq
    have := Nat.pow_pos (by decide : 0 < 6) (n := k)
    omega
  have e : X*(w*6^k) = X*(w*q)*(2^i*3^j) := by
    rw [hq]
    ac_rfl
  rw [Nat.div_div_eq_div_mul, e,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))]
  exact hx _ (Nat.mul_pos hw hpos)

/-- Along any positive step, eventual periodicity of the zero bits
already forces the absolute formula on that progression. The offset
in the forward grid is fixed first, then the grid depth is chosen. -/
theorem periodic_standard {u v : Nat} [r : Matching.Rigid u v]
    (ht : 0 < T) (h : PeriodicOutcomes u v T) :
    ∃ N, ∀ n, N ≤ n → (value u v (T*n) = 0 ↔ Matching.Ideal u v (T*n)) := by
  obtain ⟨X,_,hx⟩ := h.misses ht
  obtain ⟨p,N,hp,per⟩ := h
  refine ⟨N+34, ?_⟩
  intro n hn
  have it (k : Nat) : value u v (T*(n+p*k)) = 0 ↔ value u v (T*n) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (per _ (by omega)).trans ih
  have hsize : 34 ≤ T*n := Nat.le_trans (by omega : 34 ≤ n) (Nat.le_mul_of_pos_left _ ht)
  let k := T*n
  let top := X*(T*p*6^(k+7))
  have hg : Clear u v top (k+7) := clear_product hx _ (Nat.mul_pos ht hp) _
  have hd : 6^(k+7) ∣ top := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) X
  have hpow : T*n < 3*2^k := by
    have hh : ∀ j : Nat, j < 3*2^j := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ]; omega
    exact hh _
  have grid : value u v (top+T*n) = 0 ↔ Matching.Ideal u v (T*n) := by
    rcases r.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hd' := Nat.dvd_trans (Nat.pow_dvd_pow 6 (show k+3 ≤ k+7 by omega)) hd
      exact forward14 hd' (hg.restrict (by omega)) (by omega)
    · exact forward23 hd hg hpow hsize
  have e : T*(n+p*(X*6^(k+7))) = top+T*n := by
    unfold top
    rw [Nat.mul_add]
    ac_rfl
  have shift := it (X*6^(k+7))
  rw [e] at shift
  exact shift.symm.trans grid

theorem periodic_formula (ht : 0 < T) (h : PeriodicOutcomes 2 3 T) :
    ∃ N, ∀ n, N ≤ n → Standard (T*n) :=
  periodic_standard ht h

/-- Neither the even heaps nor the multiples of three have an ultimately
periodic zero indicator, in either starred game. -/
theorem small_steps {u v : Nat} [r : Matching.Rigid u v] (ht : T = 2 ∨ T = 3) :
    ¬ PeriodicOutcomes u v T := by
  intro h
  have pair := r.pair
  obtain ⟨N,per⟩ := periodic_standard (by omega) h
  have point (m : Nat) (hm : 3*N ≤ m) (hd : T ∣ m) :
      value u v m = 0 ↔ Matching.Ideal u v m := by
    obtain ⟨k,rfl⟩ := hd
    exact per k (by rcases ht with rfl|rfl <;> omega)
  have witness : ∃ m, 3*N+73 ≤ m ∧ value u v m = 0 ∧ ¬ Matching.Ideal u v m := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨m,hm,_,z,hr⟩ := Later14.interval (N := 3*N+73) (by omega)
      exact ⟨m,hm,z,by unfold Matching.Ideal; omega⟩
    · obtain ⟨m,hm,_,z,hr⟩ := Later23.interval (N := 3*N+73) (by omega)
      exact ⟨m,hm,z,by unfold Matching.Ideal; omega⟩
  obtain ⟨m,hm,z,hr⟩ := witness
  have h5 : 5 ∣ m := by
    by_cases d : 5 ∣ m
    · exact d
    have hz : value u v (T*m) = 0 := by
      apply (per m (by omega)).mpr
      unfold Matching.Ideal at *
      have cm : m%5 = 1 ∨ m%5 = 2 ∨ m%5 = 3 ∨ m%5 = 4 := by omega
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ht with rfl|rfl <;>
        rcases cm with e|e|e|e <;> omega
    exact False.elim (Tracks.quotient_ne ht (by omega) hz z)
  have hn : ¬ T ∣ m := fun e => hr ((point m (by omega) e).mp z)
  have shift : T ∣ m+u ∨ T ∣ m-u ∨ T ∣ m+v ∨ T ∣ m-v := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ht with rfl|rfl
    · omega
    · have h3 : m%3 = 1 ∨ m%3 = 2 := by omega
      rcases h3 with e|e <;> omega
    · omega
    · have h3 : m%3 = 1 ∨ m%3 = 2 := by omega
      rcases h3 with e|e <;> omega
  rcases shift with d | d | d | d
  · exact Tracks.add_u_ne (by omega) z ((point _ (by omega) d).mpr
      (by unfold Matching.Ideal; omega))
  · exact Tracks.sub_u_ne (by omega) (by omega) z ((point _ (by omega) d).mpr
      (by unfold Matching.Ideal; omega))
  · exact Tracks.add_v_ne (by omega) z ((point _ (by omega) d).mpr
      (by unfold Matching.Ideal; omega))
  · exact Tracks.sub_v_ne (by omega) (by omega) z ((point _ (by omega) d).mpr
      (by unfold Matching.Ideal; omega))

/-- The equivalence for the ninth subsequence. -/
theorem periodic_iff : PeriodicOutcomes 2 3 9 ↔ NoFive := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := periodic_formula (by decide : 0 < 9) h
    apply noFive_of_ninth
    refine ⟨9*N, ?_⟩
    rintro _ hm ⟨n,rfl⟩
    exact hN n (by omega)
  · intro h
    obtain ⟨N,hN⟩ := ninth_of_noFive h
    refine ⟨5,N,by decide,?_⟩
    intro n hn
    have h1 : Standard (9*n) := hN _ (by omega) (by omega)
    have h2 : Standard (9*(n+5)) := hN _ (by omega) (by omega)
    unfold Standard at h1 h2
    rw [h1, h2]
    omega

end IMark.Long.NineSlice23
