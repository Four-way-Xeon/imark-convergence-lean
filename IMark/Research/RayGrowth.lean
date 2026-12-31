import IMark.Research.RayBalance

/-!
# Uniform convergence forces frequent slow increments

For the second starred game, a full parent block whose three descendants
are not all full produces a slow increment on the multiplicative interval.
An entire ternary tree without this event contains a full generation in
one of its subtrees. This yields a long interval attaining the upper
zero density of two fifths.

To count distinct witnesses, take whole root bands [9L,27L). Their
successive threefold dilates abut without overlap, so no witness can
be counted twice. The integer L is arbitrary.
-/

namespace IMark.Long.RayGrowth

open Density RayBalance

variable {n m i j k h q a b c L : Nat}

/-- A slow gain following a full departing block, with no residue test. -/
def Fails (n : Nat) : Prop := hits n = 2 ∧ zeros (n+1) < zeros n + 4

/-- The nodes in generation i of the rooted ternary tree at n. -/
def Level (n i m : Nat) : Prop := 3^i*n ≤ m ∧ m < 3^i*(n+1)

/-- Absence of a slow gain at each of the indicated generations. -/
def Quiet (n h : Nat) : Prop := ∀ i, i ≤ h → ∀ m, Level n i m → ¬ Fails m

private theorem Level.positive (hl : Level n i m) (hn : 0 < n) : 0 < m :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hn) hl.1

private theorem Level.up (hl : Level n (i+1) m) : Level n i (m/3) := by
  unfold Level at *
  rw [Nat.pow_succ, Nat.mul_comm (3^i) 3, Nat.mul_assoc, Nat.mul_assoc 3 (3^i)] at hl
  omega

private theorem Level.attach (hl : Level (3*n+j) i m) (hj : j < 3) :
    Level n (i+1) m := by
  have h₁ := Nat.mul_le_mul_left (3^i) (show 3*n ≤ 3*n+j by omega)
  have h₂ := Nat.mul_le_mul_left (3^i) (show 3*n+j+1 ≤ 3*(n+1) by omega)
  unfold Level at *
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
  exact ⟨Nat.le_trans h₁ hl.1, Nat.lt_of_lt_of_le hl.2 h₂⟩

private theorem children (hn : 0 < n) (hf : hits n = 2) (he : ¬ Fails n)
    (j : Nat) (hj : j < 3) : hits (3*n+j) = 2 := by
  have hg : zeros n+4 ≤ zeros (n+1) := Nat.le_of_not_gt fun e => he ⟨hf,e⟩
  have := RayBalance.slide hn
  have := cap (3*n)
  have := cap (3*n+1)
  have := cap (3*n+2)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · rw [Nat.add_zero]
    omega
  · omega
  · omega

private theorem spread (hn : 0 < n) (hf : hits n = 2)
    (hq : ∀ i, i < h → ∀ m, Level n i m → ¬ Fails m)
    (hl : Level n h m) : hits m = 2 := by
  induction h generalizing m with
  | zero =>
    simp only [Level, Nat.pow_zero, Nat.one_mul] at hl
    rwa [show m = n by omega]
  | succ h ih =>
    have hu := hl.up
    have he := ih (fun i hi => hq i (by omega)) hu
    have hh := children (hu.positive hn) he (hq h (by omega) _ hu) (m%3) (by omega)
    rwa [Nat.div_add_mod] at hh

private theorem full_run (hn : 0 < n) (hw : Quiet n h) :
    ∃ z, 0 < z ∧ z ≤ 3*n+2 ∧ ∀ m, Level z h m → hits m = 2 := by
  rcases full_relative hn with hf|⟨j,hj,hf⟩
  · exact ⟨n,hn,by omega,fun _ => spread hn hf (fun i hi => hw i (by omega))⟩
  refine ⟨3*n+j,by omega,by omega,fun m hl => spread (by omega) hf ?_ hl⟩
  exact fun i hi m hm => hw (i+1) (by omega) m (hm.attach hj)

private theorem run_count (hn : 0 < n) (hf : ∀ m, n ≤ m → m < n+k → hits m = 2) :
    count 2 3 (5*n-1) (5*k) = 2*k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h₀ := hf n (by omega) (by omega)
    have h₁ := ih (n := n+1) (by omega) (fun m hl hr => hf m (by omega) (by omega))
    unfold hits window count at h₀
    unfold count at h₁ ⊢
    rw [Nat.mul_succ 5 k, Nat.add_comm (5*k), total_add,
      show 5*n-1+5 = 5*(n+1)-1 by omega, h₀, h₁]
    omega

/-- A height-h quiet tree forces an interval of 5·3^h heaps with
exactly 2·3^h losing heaps. This implication is unconditional. -/
theorem quiet_interval (hn : 0 < n) (hw : Quiet n h) :
    ∃ a, count 2 3 a (5*3^h) = 2*3^h := by
  obtain ⟨z,hz,_,hf⟩ := full_run hn hw
  refine ⟨5*(3^h*z)-1,run_count (Nat.mul_pos (Nat.pow_pos (by decide)) hz) ?_⟩
  intro m hl hr
  exact hf m ⟨hl,by rwa [Nat.mul_succ]⟩

/-- A finite quiet tree is already a certified obstruction to any
proposed bound below the displayed scale. -/
theorem quiet_lower (hn : 0 < n) (hw : Quiet n h) (hc : PaperBound 2 3 c) :
    5*3^h < 8*(c+32) := by
  obtain ⟨a,he⟩ := quiet_interval hn hw
  have hg := gap23 hc a (5*3^h)
  rw [he] at hg
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < c+32)).mp (by omega)

theorem no_uniform (hw : ∀ h, ∃ n, 0 < n ∧ Quiet n h) :
    ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  obtain ⟨n,hn,h⟩ := hw (8*(c+32))
  have := quiet_lower hn h hc
  have : 8*(c+32) < 3^(8*(c+32)) := Nat.lt_pow_self (by decide)
  omega

/-- Growth tests away from the three residues 0,1,2 at modulus q. -/
def test (q n : Nat) : Nat :=
  if 3 ≤ n%q ∧ hits n = 2 ∧ zeros (n+1) < zeros n+4 then 1 else 0

/-- A root whose residue modulo 9 is at least three has all descendants
through generation h away from 0,1,2 modulo 3^(h+2). -/
theorem residue (hr : 3 ≤ n%9) (hi : i ≤ h) (hl : Level n i m) :
    3 ≤ m % 3^(h+2) := by
  have hp : 0 < 3^i := Nat.pow_pos (by decide)
  have h₁ := Nat.mul_le_mul_left (3^i) (show 9*(n/9)+3 ≤ n by omega)
  have h₂ := Nat.mul_le_mul_left (3^i) (show n+1 ≤ 9*(n/9+1) by omega)
  rw [Nat.mul_add, ← Nat.mul_assoc] at h₁
  rw [← Nat.mul_assoc (3^i) 9, Nat.mul_succ (3^i*9)] at h₂
  have div : 3^i*9 ∣ 3^(h+2) := by
    rw [show (9 : Nat) = 3^2 by decide, ← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  have ht : m%(3^i*9) = m - 3^i*9*(n/9) := by
    have e : m = m-3^i*9*(n/9) + 3^i*9*(n/9) := by unfold Level at hl; omega
    conv => lhs; rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by unfold Level at hl; omega)]
  have hg := Nat.mod_le (m%3^(h+2)) (3^i*9)
  rw [Nat.mod_mod_of_dvd _ div,ht] at hg
  unfold Level at hl
  omega

theorem forced (hc : PaperBound 2 3 c) (ht : 8*(c+32) ≤ 5*3^h)
    (hr : 3 ≤ n%9) : ∃ i, i ≤ h ∧ ∃ m, Level n i m ∧ test (3^(h+2)) m = 1 := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_ge ht
  apply quiet_lower (n := n) (by omega) _ hc
  intro i hi m hl hf
  exact no ⟨i,hi,m,hl,by unfold test; rw [ite_eq_left ⟨residue hr hi hl,hf⟩]⟩

/-! ## Counting distinct witnesses -/

private def eligible (n : Nat) := if 3 ≤ n%9 then 1 else 0

private theorem eligible_nine (t : Nat) : total eligible (9*t) 9 = 6 := by
  simp [total,eligible,Nat.add_assoc]

private theorem eligible_band (a k : Nat) : total eligible (9*a) (9*k) = 6*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ 9 k,total_add,ih,← Nat.mul_add,eligible_nine]
    omega

private def layer (f : Nat → Nat) (i n : Nat) := total f (3^i*n) (3^i)

private def tree (f : Nat → Nat) (h n : Nat) := total (fun i => layer f i n) 0 (h+1)

private theorem item (f : Nat → Nat) (hl : a ≤ n) (hr : n < a+k) :
    f n ≤ total f a k := by
  rw [show k = n-a+(a+k-n-1+1) by omega,total_add,Nat.add_sub_of_le hl,total]
  omega

private theorem tally (hr : 3 ≤ n%9) (hn : ¬ Quiet n h) :
    1 ≤ tree (test (3^(h+2))) h n := by
  unfold Quiet at hn
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hn
  obtain ⟨hle,hi⟩ := Classical.not_imp.mp hi
  obtain ⟨m,hm⟩ := Classical.not_forall.mp hi
  obtain ⟨hl,hf⟩ := Classical.not_imp.mp hm
  have he : test (3^(h+2)) m = 1 := by
    unfold test
    rw [ite_eq_left ⟨residue hr hle hl,Classical.byContradiction hf⟩]
  apply Nat.le_trans _ (item (fun i => layer (test (3^(h+2))) i n)
    (Nat.zero_le i) (by omega : i < 0+(h+1)))
  unfold layer
  rw [← he]
  exact item _ hl.1 (by rw [← Nat.mul_succ];exact hl.2)

private theorem layer_sum (f : Nat → Nat) (i a k : Nat) :
    total (layer f i) a k = total f (3^i*a) (3^i*k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total_add,ih,Nat.mul_succ (3^i) k,total_add,← Nat.mul_add]
    simp only [total,layer,Nat.add_zero]

private theorem add_fun (f g : Nat → Nat) (a k : Nat) :
    total (fun i => f i + g i) a k = total f a k + total g a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [total,ih,total,total]; omega

private theorem tree_sum (f : Nat → Nat) (h a : Nat) :
    total (tree f h) a (2*a) = total f a (3^(h+1)*a-a) := by
  induction h with
  | zero =>
    have he : tree f 0 = f := by funext n; simp [tree,layer,total]
    rw [he,show 3^(0+1)*a-a = 2*a by omega]
  | succ h ih =>
    have he : tree f (h+1) = fun n => tree f h n + layer f (h+1) n := by
      funext n
      unfold tree
      rw [total_add _ 0 (h+1) 1]
      simp [total]
    have hlo : a ≤ 3^(h+1)*a := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hlen : 3^(h+1+1)*a-a = (3^(h+1)*a-a) + 3^(h+1)*(2*a) := by
      rw [Nat.pow_succ _ (h+1),Nat.mul_comm (3^(h+1)) 3,Nat.mul_assoc,
        Nat.mul_left_comm (3^(h+1)) 2]
      omega
    rw [he,add_fun,ih,layer_sum,hlen,total_add f a (3^(h+1)*a-a),
      Nat.add_sub_of_le hlo]

private theorem compare {f g : Nat → Nat}
    (he : ∀ i, a ≤ i → i < a+k → f i ≤ g i) : total f a k ≤ total g a k := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [total,total]
    exact Nat.add_le_add (he _ (by omega) (by omega))
      (ih (fun i hl hr => he i (by omega) (by omega)))

private theorem band_length (h L : Nat) :
    3^(h+1)*(9*L)-9*L = (27*3^h-9)*L := by
  rw [Nat.mul_sub_right_distrib, Nat.pow_succ]
  congr 1
  rw [show 27 = (3:Nat)*9 by decide]
  ac_rfl

/-- If this finite count is small, a whole ternary tree is quiet. The
root is in `[9*L,27*L)`. The interval being counted is
`[9*L,27*3^h*L)`. All distinct levels of the root band are disjoint. -/
theorem quiet_of_few (he : total (test (3^(h+2))) (9*L) ((27*3^h-9)*L) < 12*L) :
    ∃ n, 9*L ≤ n ∧ n < 27*L ∧ 3 ≤ n%9 ∧ Quiet n h := by
  apply Classical.byContradiction
  intro no
  have hs : total eligible (9*L) (2*(9*L)) ≤ total (tree (test (3^(h+2))) h) (9*L) (2*(9*L)) := by
    apply compare
    intro n hl hr
    unfold eligible
    split
    · rename_i hn
      exact tally hn (fun hw => no ⟨n,hl,by omega,hn,hw⟩)
    exact Nat.zero_le _
  rw [tree_sum,band_length] at hs
  rw [show 2*(9*L) = 9*(2*L) by omega,eligible_band] at hs
  omega

/-- A linear lower bound on slow gains in every such interval, conditional
only on a uniform convergence bound c and the chosen depth. -/
theorem frequency (hc : PaperBound 2 3 c) (ht : 8*(c+32) ≤ 5*3^h) (L : Nat) :
    12*L ≤ total (test (3^(h+2))) (9*L) ((27*3^h-9)*L) := by
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨n,_,_,hr,hw⟩ := quiet_of_few he
  have := quiet_lower (n := n) (by omega) hw hc
  omega

/-- A positive lower density estimate in prefixes of arbitrary length. -/
theorem prefix_lower (hc : PaperBound 2 3 c) (ht : 8*(c+32) ≤ 5*3^h) (N : Nat) :
    12*(N/(27*3^h)) ≤ total (test (3^(h+2))) 0 N := by
  let L := N/(27*3^h)
  have hp : 0 < 3^h := Nat.pow_pos (by decide)
  have he : 9*L+(27*3^h-9)*L ≤ N := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    exact Nat.mul_div_le _ _
  have t := total_add (test (3^(h+2))) 0 (9*L) ((27*3^h-9)*L)
  rw [Nat.zero_add] at t
  have t' := total_add (test (3^(h+2))) 0 (9*L+(27*3^h-9)*L) (N-(9*L+(27*3^h-9)*L))
  rw [Nat.add_sub_of_le he] at t'
  change 12*L ≤ _
  have := frequency hc ht L
  omega

theorem no_uniform_of_few (he : ∀ h, ∃ L,
    total (test (3^(h+2))) (9*L) ((27*3^h-9)*L) < 12*L) :
    ¬ ∃ c, PaperBound 2 3 c := by
  apply no_uniform
  intro h
  obtain ⟨L,hL⟩ := he h
  obtain ⟨n,_,_,hr,hw⟩ := quiet_of_few hL
  exact ⟨n,by omega,hw⟩

end IMark.Long.RayGrowth
