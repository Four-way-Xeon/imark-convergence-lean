import IMark.Research.Density
import IMark.Research.Matching
import IMark.Research.PhaseScale

/-!
# Rigidity when the loss of zeros on each multiplicative interval is bounded

At a full window the zeros lie in a pair of residues modulo five. On a
short run of full windows this pair has a unique centre, called its phase.
Exact division forces the phase to scale by two and three wherever both
ends have full windows. Distinct phases at neighbouring scales cost at
least one unit of loss in the intervening windows.
-/

namespace IMark.Long.PhaseDensity

open Tracks Density
open scoped Classical

variable {u v B C i j k n m a b r s d t : Nat}

/-! ## A multiplicative chain of closely spaced, distinct residues -/

private inductive Scale : Nat → Prop where
  | one : Scale 1
  | two {k : Nat} : Scale k → Scale (2*k)
  | three {k : Nat} : Scale k → Scale (3*k)

private theorem Scale.pos (h : Scale d) : 0 < d := by
  induction h <;> omega

private theorem Scale.unit (h : Scale d) : d%5 ≠ 0 := by
  induction h <;> omega

private theorem Scale.mul (ha : Scale a) (hb : Scale b) : Scale (a*b) := by
  induction ha with
  | one => simpa using hb
  | two _ ih => rw [Nat.mul_assoc]; exact ih.two
  | three _ ih => rw [Nat.mul_assoc]; exact ih.three

private theorem Scale.pow (ha : Scale a) (k : Nat) : Scale (a^k) := by
  induction k with
  | zero => exact .one
  | succ k ih => rw [Nat.pow_succ]; exact ih.mul ha

private theorem scale_smooth (h : PhaseScale.Smooth n) : Scale n := by
  obtain ⟨i,j,rfl⟩ := h
  exact ((Scale.one.two.two).pow i).mul ((Scale.one.three).pow j)

private theorem residue_mul (e : a%5 ≠ b%5) (hu : t%5 ≠ 0) :
    (a*t)%5 ≠ (b*t)%5 := by
  rw [Nat.mul_mod, Nat.mul_mod b]
  have : t%5 = 1 ∨ t%5 = 2 ∨ t%5 = 3 ∨ t%5 = 4 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> omega

-- If a close pair has the same residue, its ratio can be raised just
-- enough to overtake two. Multiplying the smaller power by two then
-- gives a close pair with different residues.
private theorem near (M : Nat) (hp : 0 < M) :
    ∃ a b, Scale a ∧ Scale b ∧ a < b ∧ a%5 ≠ b%5 ∧ M*b < (M+1)*a := by
  obtain ⟨a,b,ha',hb',lt,close,_⟩ := PhaseScale.close M hp
  have ha := scale_smooth ha'
  have hb := scale_smooth hb'
  by_cases e : a%5 = b%5
  · obtain ⟨k,lo,hi,_⟩ := PhaseScale.overtakes ha.pos lt
    have diff : (2*a^(k+1))%5 ≠ (b^(k+1))%5 := by
      have eq : (a^(k+1))%5 = (b^(k+1))%5 := by rw [Nat.pow_mod, e, ← Nat.pow_mod]
      have := (ha.pow (k+1)).unit
      omega
    have ne : 2*a^(k+1) ≠ b^(k+1) := fun h => diff (by rw [h])
    refine ⟨_,_,(ha.pow (k+1)).two,hb.pow (k+1),by omega,diff,?_⟩
    calc
      M*b^(k+1) = M*b*b^k := by rw [Nat.pow_succ]; ac_rfl
      _ < ((M+1)*a)*b^k := Nat.mul_lt_mul_of_pos_right close (Nat.pow_pos hb.pos)
      _ < ((M+1)*a)*(2*a^k) := Nat.mul_lt_mul_of_pos_left lo (Nat.mul_pos (by omega) ha.pos)
      _ = (M+1)*(2*a^(k+1)) := by rw [Nat.pow_succ]; ac_rfl
  exact ⟨a,b,ha,hb,lt,e,close⟩

private theorem chain (K : Nat) (hp : 0 < K) :
    ∃ a b, Scale a ∧ Scale b ∧ a < b ∧ a%5 ≠ b%5 ∧ b^K ≤ 2*a^K := by
  obtain ⟨a,b,ha,hb,lt,diff,h⟩ := near (2*K) (by omega)
  refine ⟨a,b,ha,hb,lt,diff,?_⟩
  have grow (i : Nat) (hi : i ≤ K) : K*b^i ≤ (K+i)*a^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : (K+i)*b ≤ (K+i+1)*a := by
        have h₁ := Nat.mul_le_mul_right (b-a) (by omega : K+i ≤ 2*K)
        rw [Nat.mul_sub, Nat.mul_sub] at h₁
        rw [Nat.succ_mul (2*K)] at h
        rw [Nat.succ_mul (K+i)]
        omega
      calc
        K*b^(i+1) = K*b^i*b := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ (K+i)*a^i*b := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (K+i)*b*a^i := by ac_rfl
        _ ≤ (K+i+1)*a*a^i := Nat.mul_le_mul_right _ step
        _ = (K+(i+1))*a^(i+1) := by rw [Nat.pow_succ]; ac_rfl
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← Nat.mul_assoc, Nat.mul_two]
  exact grow K (Nat.le_refl _)

/-! ## Full windows, phases and exact division -/

private def Good (u v n : Nat) : Prop :=
  ∀ j, j < 9 → window u v (n+j) = 2

private noncomputable def phase (u v n : Nat) :=
  if h : ∃ r, Pattern u v n (n+12) r then Classical.choose h else 0

private theorem Good.pattern (g : Good u v n) (h : Row u v) :
    Pattern u v n (n+12) (phase u v n) := by
  have hp : ∃ r, Pattern u v n (n+12) r := by
    apply full_pattern h (a := n) (B := n+8) (by omega)
    intro x hl hu
    simpa only [Nat.add_sub_of_le hl] using g (x-n) (by omega)
  rw [phase, dite_eq_left hp]
  exact Classical.choose_spec hp

private theorem exact_flank (h : Row u v) (p : Pattern u v n (n+12) r)
    (hl : n ≤ m) (hr : m ≤ n+4) (hz : value u v m = 0) : flank u m r := by
  have e₁ : ¬ flank u (m+u) r :=
    fun hf => add_u_ne (by unfold Row at h; omega) hz
      (p _ (by omega) (by unfold Row at h; omega) hf)
  have e₂ : ¬ flank u (m+v) r :=
    fun hf => add_v_ne (by unfold Row at h; omega) hz
      (p _ (by omega) (by unfold Row at h; omega) hf)
  unfold flank at *
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem flank_samples (h : Row u v) (p : Pattern u v n (n+4) r) :
    ∃ x y, n ≤ x ∧ x ≤ n+4 ∧ n ≤ y ∧ y ≤ n+4 ∧ (x+u)%5 = r%5 ∧
      y%5 = (r+u)%5 ∧ value u v x = 0 ∧ value u v y = 0 := by
  let x := n+(r+10-u-n%5)%5
  let y := n+(r+u+5-n%5)%5
  have hu : u ≤ 2 := by unfold Row at h; omega
  have hx : (x+u)%5 = r%5 := by unfold x; omega
  have hy : y%5 = (r+u)%5 := by unfold y; omega
  have h₁ : n ≤ x ∧ x ≤ n+4 := by unfold x; omega
  have h₂ : n ≤ y ∧ y ≤ n+4 := by unfold y; omega
  exact ⟨x,y,h₁.1,h₁.2,h₂.1,h₂.2,hx,hy,p x h₁.1 h₁.2 (Or.inl hx),
    p y h₂.1 h₂.2 (Or.inr hy)⟩

private theorem unique (h : Row u v) (g : Good u v n) (p : Pattern u v n (n+4) r) :
    phase u v n % 5 = r%5 := by
  obtain ⟨x,y,hl,hr,hl',hr',hx,hy,zx,zy⟩ := flank_samples h p
  have e₁ := exact_flank h (g.pattern h) hl hr zx
  have e₂ := exact_flank h (g.pattern h) hl' hr' zy
  unfold flank at e₁ e₂
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem flank_mod (u d x s : Nat) : flank u (d*x) s ↔ flank u (d*(x%5)) (s%5) := by
  have e : (d*(x%5))%5 = (d*x)%5 := by
    rw [Nat.mul_mod d (x%5), Nat.mod_mod, ← Nat.mul_mod]
  unfold flank
  rw [Nat.add_mod (d*x) u, Nat.add_mod (d*(x%5)) u, e]
  omega

private theorem table (h : Row u v) (hd : d = 2 ∨ d = 3) {x y r s : Nat}
    (hx : (x+u)%5 = r%5) (hy : y%5 = (r+u)%5)
    (h₁ : ¬ flank u (d*x) s) (h₂ : ¬ flank u (d*y) s) : s%5 = (d*r)%5 := by
  have hf : ∀ i j : Fin 5, ¬ flank u (d*((i.val+5-u)%5)) j.val →
      ¬ flank u (d*((i.val+u)%5)) j.val → j.val = (d*i.val)%5 := by
    unfold flank
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl <;> decide +kernel
  have hu : u ≤ 2 := by unfold Row at h; omega
  rw [flank_mod,show x%5 = (r%5+5-u)%5 by omega] at h₁
  rw [flank_mod,show y%5 = (r%5+u)%5 by omega] at h₂
  have he := hf ⟨r%5,by omega⟩ ⟨s%5,by omega⟩ h₁ h₂
  change s%5 = (d*(r%5))%5 at he
  rwa [Nat.mul_mod d (r%5), Nat.mod_mod, ← Nat.mul_mod] at he

private theorem step (h : Row u v) (hn : 0 < n) (hd : d = 2 ∨ d = 3)
    (g : Good u v n) (g' : Good u v (d*n)) :
    phase u v (d*n) % 5 = (d * phase u v n)%5 := by
  obtain ⟨x,y,hl,hr,hl',hr',hx,hy,zx,zy⟩ := flank_samples h
    (r := phase u v n) (n := n) (fun x lo hi => g.pattern h x lo (by omega))
  have e₁ : ¬ flank u (d*x) (phase u v (d*n)) :=
    fun hf => quotient_ne hd (by omega)
      (g'.pattern h (d*x) (by rcases hd with rfl|rfl <;> omega)
        (by rcases hd with rfl|rfl <;> omega) hf) zx
  have e₂ : ¬ flank u (d*y) (phase u v (d*n)) :=
    fun hf => quotient_ne hd (by omega)
      (g'.pattern h (d*y) (by rcases hd with rfl|rfl <;> omega)
        (by rcases hd with rfl|rfl <;> omega) hf) zy
  exact table h hd hx hy e₁ e₂

private def Complete (u v n D : Nat) :=
  ∀ d, 0 < d → d ≤ D → Good u v (d*n)

private theorem Complete.trim (hc : Complete u v n m) (hle : d ≤ m) : Complete u v n d :=
  fun x hx hi => hc _ hx (by omega)

private theorem scaled_step (h : Row u v) (hn : 0 < n) (hp : 0 < d)
    (hm : m = 2 ∨ m = 3) (hc : Complete u v n (m*d))
    (ih : Complete u v n d → phase u v (d*n)%5 = (d*phase u v n)%5) :
    phase u v (m*d*n)%5 = (m*d*phase u v n)%5 := by
  have hd : d ≤ m*d := Nat.le_mul_of_pos_left _ (by omega)
  have he := step h (Nat.mul_pos hp hn) hm (hc _ hp hd)
    (by rw [← Nat.mul_assoc]; exact hc _ (by omega) (Nat.le_refl _))
  rw [Nat.mul_assoc, he, Nat.mul_mod, ih (hc.trim hd), ← Nat.mul_mod, Nat.mul_assoc]

private theorem scaled (h : Row u v) (hn : 0 < n) (hd : Scale d) (hc : Complete u v n d) :
    phase u v (d*n)%5 = (d*phase u v n)%5 := by
  induction hd with
  | one => simp
  | two h' ih => exact scaled_step h hn h'.pos (.inl rfl) hc ih
  | three h' ih => exact scaled_step h hn h'.pos (.inr rfl) hc ih

/-- Loss in a five-heap sliding window. -/
def deficit (u v n : Nat) := 2 - window u v n

private theorem member_le (f : Nat → Nat) (hi : a ≤ i) (hj : i < a+k) :
    f i ≤ total f a k := by
  rw [show k = i-a+(a+k-i-1+1) by omega, total_add, Nat.add_sub_of_le hi, total]
  omega

private theorem extend (f : Nat → Nat) (hi : i ≤ j) : total f a i ≤ total f a j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [total_add]
  omega

private theorem transition (h : Row u v) (g : Good u v n) (g' : Good u v m)
    (hn : n ≤ m) (diff : phase u v n%5 ≠ phase u v m%5) :
    0 < total (deficit u v) n (m-n) := by
  apply Classical.byContradiction
  intro no
  have full (x) (hl : n ≤ x) (hu : x ≤ m) : window u v x = 2 := by
    by_cases he : x = m
    · subst x
      exact g' 0 (by decide)
    have hx := member_le (deficit u v) hl (by omega : x < n+(m-n))
    have := (window_info h x).1
    change 2 - window u v x ≤ total (deficit u v) n (m-n) at hx
    omega
  obtain ⟨r,hr⟩ := full_pattern h hn full
  apply diff
  exact (unique h g (r := r) fun x hl hu => hr x hl (by omega)).trans
    (unique h g' (r := r) fun x hl hu => hr x (by omega) hu).symm

-- Use a^k, a^(k-1)*b, ..., b^k. Whenever the original phase is
-- nonzero, each consecutive pair has different phases modulo five.
private theorem cost (h : Row u v) (ha : Scale a) (hb : Scale b)
    (lt : a < b) (diff : a%5 ≠ b%5) (hn : 0 < n) (hc : Complete u v n (b^k))
    (bad : phase u v n%5 ≠ 0) :
    k ≤ total (deficit u v) (a^k*n) (b^k*n-a^k*n) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have hpos := ha.pos
    have hp := (hb.pow k).pos
    have hp' := (hb.pow (k+1)).pos
    have hle : b^k*a ≤ b^(k+1) := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have h₁ : a ≤ b^(k+1) := Nat.le_trans (Nat.le_mul_of_pos_left _ hp) hle
    have h₂ := (hb.pow k).mul ha
    have hpref : Complete u v (a*n) (b^k) := by
      intro d hd hl
      rw [← Nat.mul_assoc]
      exact hc _ (Nat.mul_pos hd hpos) (Nat.le_trans (Nat.mul_le_mul_right _ hl) hle)
    have bad' : phase u v (a*n)%5 ≠ 0 := by
      rw [scaled h hn ha (hc.trim h₁)]
      simpa using residue_mul (b := 0) ha.unit bad
    have first := ih (Nat.mul_pos hpos hn) hpref bad'
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.mul_assoc] at first
    have ne : phase u v (b^k*a*n)%5 ≠ phase u v (b^(k+1)*n)%5 := by
      rw [scaled h hn h₂ (hc.trim hle), scaled h hn (hb.pow (k+1)) hc, Nat.pow_succ,
        Nat.mul_comm (b^k) a, Nat.mul_comm (b^k) b]
      exact residue_mul (residue_mul diff (hb.pow k).unit) bad
    have le₁ := Nat.mul_le_mul_right n hle
    have le₂ : a^(k+1)*n ≤ b^k*a*n := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    have last := transition h (hc _ h₂.pos hle) (hc _ hp' (Nat.le_refl _)) le₁ ne
    rw [show b^(k+1)*n-a^(k+1)*n =
      (b^k*a*n-a^(k+1)*n) + (b^(k+1)*n-b^k*a*n) by omega,
      total_add, Nat.add_sub_of_le le₂]
    exact Nat.add_le_add first last

/-- A bounded number of missing zeros among the sliding windows starting
in every interval `[N,3N)` above the threshold. -/
def FewDeficits (u v B C : Nat) : Prop :=
  ∀ n, B ≤ n → total (deficit u v) n (2*n) ≤ C

private theorem detector (h : Row u v) (C : Nat) :
    ∃ A D, 0 < A ∧ 0 < D ∧ ∀ n, 0 < n →
      total (deficit u v) (A*n) (2*(A*n)) ≤ C →
      Complete u v n D → (value u v n = 0 ↔ Matching.Ideal u v n) := by
  obtain ⟨a,b,ha,hb,lt,diff,bound⟩ := chain (C+1) (by omega)
  refine ⟨a^(C+1),b^(C+1),(ha.pow _).pos,(hb.pow _).pos,?_⟩
  intro n hn hh hc
  have hp' := (hb.pow (C+1)).pos
  have gn : Good u v n := by simpa using hc 1 (by decide) (by omega)
  have phase_zero : phase u v n%5 = 0 := by
    apply Classical.byContradiction
    intro bad
    have hl := cost h ha hb lt diff (by omega) hc bad
    have hi := Nat.mul_le_mul_right n bound
    rw [Nat.mul_assoc] at hi
    have hm := extend (deficit u v) (a := a^(C+1)*n)
      (by omega : b^(C+1)*n-a^(C+1)*n ≤ 2*(a^(C+1)*n))
    omega
  have eq : flank u n (phase u v n) ↔ Matching.Ideal u v n := by
    unfold flank Matching.Ideal
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  exact Iff.trans ⟨exact_flank h (gn.pattern h) (Nat.le_refl _) (by omega),
    gn.pattern h _ (Nat.le_refl _) (by omega)⟩ eq

/-! ## Bounded counts on multiplicative intervals -/

/-- A sufficient amount of information about the counts on `[n,3n)`.
The constant measures loss after multiplying by five. -/
def Near (u v B C : Nat) : Prop :=
  ∀ n, B ≤ n → 4*n ≤ 5*count u v n (2*n) + C

/-- Upper bounds uniform over all intervals `[n,3n)` on a tail. -/
def Rare (f : Nat → Nat) (B C : Nat) : Prop :=
  ∀ n, B ≤ n → total f n (2*n) ≤ C

/-- Both kinds of errors count: missing an ordinary zero, or placing
a zero at any of the three other residues. -/
noncomputable def mismatch (u v n : Nat) : Nat :=
  if value u v n = 0 ↔ Matching.Ideal u v n then 0 else 1

private theorem total_add_fun (f g : Nat → Nat) (a k : Nat) :
    total (fun n => f n + g n) a k = total f a k + total g a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [total,ih,total,total]; omega

private theorem total_mono {f g : Nat → Nat} (h : ∀ n, a ≤ n → f n ≤ g n) (k : Nat) :
    total f a k ≤ total g a k := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [total, total]
    exact Nat.add_le_add (h _ (Nat.le_refl _)) (ih fun i hi => h i (by omega))

private theorem pullback (f : Nat → Nat) (hd : 0 < d) (j n k : Nat) :
    total (fun i => f (d*i+j)) n k ≤ total f (d*n+j) (d*k) := by
  induction k generalizing n with
  | zero => simp [total]
  | succ k ih =>
    rw [total, Nat.mul_succ d k, Nat.add_comm (d*k), total_add,
      show d*n+j+d = d*(n+1)+j by rw [Nat.mul_succ]; omega]
    exact Nat.add_le_add (member_le f (Nat.le_refl _) (by omega)) (ih _)

private theorem window_balance (h : Row u v) (a k : Nat) :
    total (deficit u v) a k + total (window u v) a k = 2*k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [total,total]
    have eq : deficit u v a + window u v a = 2 := by
      unfold deficit
      have := (window_info h a).1
      omega
    have := ih (a+1)
    omega

theorem deficit_upper (h : Row u v) (a k : Nat) :
    total (deficit u v) a k + 5*count u v a k ≤ 2*k+7 := by
  have := initial_loss h a k
  have := window_balance h a k
  omega

theorem Near.deficits (hn : Near u v B C) (h : Row u v) : FewDeficits u v B (C+7) := by
  intro n hi
  have := hn n hi
  have := initial_loss h n (2*n)
  have := window_balance h n (2*n)
  omega

private theorem finite_sum (f : Nat → Nat → Nat) (a k n t C : Nat)
    (h : ∀ i, a ≤ i → i < a+k → total (f i) n t ≤ C) :
    total (fun x => total (fun i => f i x) a k) n t ≤ k*C := by
  induction k generalizing a with
  | zero =>
    simp only [total, Nat.zero_mul]
    clear h
    induction t generalizing n with
    | zero => exact Nat.le_refl _
    | succ t ih => rw [total, Nat.zero_add]; exact ih _
  | succ k ih =>
    simp only [total]
    rw [total_add_fun, Nat.succ_mul]
    have x := h a (Nat.le_refl _) (by omega)
    have y := ih (a+1) (fun i hl hr => h i (by omega) (by omega))
    omega

private theorem bounded_by_sum {f g : Nat → Nat}
    (h : ∀ x, n ≤ x → x < n+k → f x ≤ g x) : total f n k ≤ total g n k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [total,total]
    exact Nat.add_le_add (h _ (Nat.le_refl _) (by omega))
      (ih fun i lo hi => h i (by omega) (by omega))

/-- The local version asks only for a small loss on a specified band
and finite bounds on the pulled-back intervals. A and D are chosen
before the possibly much larger second budget F. -/
theorem local_rigidity (h : Row u v) (C : Nat) :
    ∃ A D, 0 < A ∧ 0 < D ∧ ∀ n k F, 0 < n →
      (∀ x, n ≤ x → x < n+k → total (deficit u v) (A*x) (2*(A*x)) ≤ C) →
      (∀ d j, 1 ≤ d → d ≤ D → j < 9 → total (deficit u v) (d*n+j) (d*k) ≤ F) →
      total (mismatch u v) n k ≤ D*(9*F) := by
  obtain ⟨A,D,ha,hd,test⟩ := detector h C
  refine ⟨A,D,ha,hd,?_⟩
  intro n k F hn first second
  let f (d j i) := deficit u v (d*i+j)
  have inner (d : Nat) (lo : 1 ≤ d) (hi : d ≤ D) :
      total (fun x => total (fun j => f d j x) 0 9) n k ≤ 9*F :=
    finite_sum (f d) 0 9 n k F (fun j _ hj =>
      Nat.le_trans (pullback (deficit u v) lo j n k) (second d j lo hi (by omega)))
  have outer := finite_sum (fun d i => total (fun j => f d j i) 0 9)
    1 D n k (9*F) (fun d lo hi => inner d lo (by omega))
  apply Nat.le_trans _ outer
  apply bounded_by_sum
  intro i hi hi'
  unfold mismatch
  split
  · exact Nat.zero_le _
  next he =>
    have no : ¬ Complete u v i D := fun hc => he (test i (by omega) (first i hi hi') hc)
    unfold Complete Good at no
    obtain ⟨d,hd'⟩ := Classical.not_forall.mp no
    obtain ⟨hp,hd'⟩ := Classical.not_imp.mp hd'
    obtain ⟨hle,hd'⟩ := Classical.not_imp.mp hd'
    obtain ⟨j,hj⟩ := Classical.not_forall.mp hd'
    obtain ⟨hl,hw⟩ := Classical.not_imp.mp hj
    have hm : 1 ≤ f d j i := by
      unfold f deficit
      have := (window_info h (d*i+j)).1
      omega
    exact Nat.le_trans (Nat.le_trans hm
      (member_le (fun j => f d j i) (Nat.zero_le j) (by omega : j < 0+9)))
      (member_le (fun d => total (fun j => f d j i) 0 9) hp (by omega))

/-- Bounded total loss forces a bounded number of deviations from the
*specific* phase centred at zero. The bound need not be small. -/
theorem FewDeficits.rigid (hf : FewDeficits u v B C) (h : Row u v) :
    ∃ K, Rare (mismatch u v) (B+1) K := by
  obtain ⟨A,D,ha,_,test⟩ := local_rigidity h C
  refine ⟨D*(9*C),?_⟩
  intro n hn
  apply test n (2*n) C (by omega)
  · intro x hx _
    have := Nat.le_mul_of_pos_left x ha
    exact hf _ (by omega)
  · intro d j lo _ _
    have := Nat.le_mul_of_pos_left n lo
    have up : d*(2*n) ≤ 2*(d*n+j) := by rw [Nat.mul_left_comm d 2]; omega
    exact Nat.le_trans (extend _ up) (hf _ (by omega))

theorem Near.rigid (hn : Near u v B C) (h : Row u v) :
    ∃ K, Rare (mismatch u v) (B+1) K := (hn.deficits h).rigid h

private def usual (u v n : Nat) := if n%5 = u ∨ n%5 = v then 1 else 0

private theorem usual_five (h : Row u v) (n : Nat) : total (usual u v) n 5 = 2 := by
  have hf : ∀ i : Fin 5, total (usual u v) i.val 5 = 2 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have eq (i : Nat) : usual u v (n+i) = usual u v (n%5+i) := by
    unfold usual
    rw [Nat.add_mod n i, Nat.add_mod (n%5) i, Nat.mod_mod]
  have f := hf ⟨n%5,by omega⟩
  change total (usual u v) (n%5) 5 = 2 at f
  simpa only [total, Nat.add_assoc, eq 1, eq 2, eq 3, eq 4,
    show usual u v n = usual u v (n%5) from eq 0] using f

private theorem usual_lower (h : Row u v) (n k : Nat) :
    2*k ≤ 5*total (usual u v) n k + 8 := by
  have eq (t : Nat) : total (usual u v) n (5*t) = 2*t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.mul_succ 5 t, total_add, ih, usual_five h]
      omega
  have hle := extend (usual u v) (a := n) (show 5*(k/5) ≤ k by omega)
  rw [eq] at hle
  omega

theorem Rare.near (hr : Rare (mismatch u v) B C) (h : Row u v) :
    Near u v B (5*C+8) := by
  intro n hn
  have he : total (usual u v) n (2*n) ≤
      total (fun x => mark u v x + mismatch u v x) n (2*n) := by
    apply total_mono
    intro x _
    unfold usual mark mismatch Matching.Ideal
    split <;> split <;> split <;> grind
  rw [total_add_fun] at he
  have := hr n hn
  have := usual_lower h n (2*n)
  unfold count
  omega

/-- For the two starred games, bounded loss relative to two fifths on
multiplicative intervals is equivalent to bounded Hamming distance from
the phase-zero word on those intervals. -/
theorem rigidity_iff (h : Row u v) :
    (∃ B C, Near u v B C) ↔ ∃ B C, Rare (mismatch u v) B C := by
  constructor
  · rintro ⟨B,C,hn⟩
    exact ⟨B+1,hn.rigid h⟩
  · rintro ⟨B,C,hr⟩
    exact ⟨B,5*C+8,hr.near h⟩

private theorem count_cap (u v a k : Nat) : count u v a k ≤ k := by
  unfold count
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [total]
    have := ih (a+1)
    have : mark u v a ≤ 1 := by unfold mark; split <;> omega
    omega

/-- It suffices to bound the losses at origins on an arithmetic progression
with a fixed shift. This includes both conditional exact count laws. -/
theorem near_of_aligned (d s : Nat) (hd : 0 < d) (hs : s ≤ d)
    (h : ∀ n, B ≤ n → 4*(d*n) ≤ 5*count u v (d*n-s) (2*(d*n)) + C) :
    Near u v (d*(B+1)) (C+14*d) := by
  intro x hx
  have hlo : B+1 ≤ x/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have hle := Nat.mul_le_mul_left d hlo
  rw [Nat.mul_succ] at hle
  have hm := Nat.mod_lt x hd
  have hh := Nat.mod_add_div x d
  have hi := h (x/d) (by omega)
  let a := d*(x/d)-s
  have he : a ≤ x ∧ x ≤ a+2*d := by unfold a; omega
  have hc := count_cap u v a (x-a)
  have had := total_add (mark u v) a (x-a) (2*x)
  rw [Nat.add_sub_of_le he.1] at had
  have hb := extend (mark u v) (a := a) (by omega : 2*(d*(x/d)) ≤ x-a+2*x)
  unfold count at hi hc ⊢
  rw [show d*(x/d)-s = a from rfl] at hi
  omega

/-- A bounded multiplicative loss already rules out uniform convergence. -/
theorem Near.no_bound (hn : Near u v B C) (h : Row u v) : ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let n := B+(C+8)*(c+41)
    have hlo : C+8 ≤ (2*n)/(c+41) := (Nat.le_div_iff_mul_le (by omega)).mpr (by unfold n; omega)
    have := hn n (by unfold n; omega)
    have := gap14 hc n (2*n)
    omega
  · let n := B+(C+8)*(c+32)
    have hlo : C+8 ≤ (2*n)/(c+32) := (Nat.le_div_iff_mul_le (by omega)).mpr (by unfold n; omega)
    have := hn n (by unfold n; omega)
    have := gap23 hc n (2*n)
    omega

end IMark.Long.PhaseDensity
