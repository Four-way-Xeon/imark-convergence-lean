import IMark.Research.IndependentPowers
import IMark.Research.GapProjection

/-!
# Projection and empty-block tests at independent bases

The two projections can be arbitrary multiplicatively independent
integers. A hit on either side of the projected position is allowed.
On an infinite word with unbounded gaps the bases allowing this
test, even just at some positive power, all belong to at most one
multiplicative dependence class. A one-way empty-block rule in any
base also gives such a projection at a power of that base.
-/

namespace IMark.Gaps

variable {B : Nat → Bool} {a b d x y k l A K L R : Nat}

/-- A two-sided error budget around the rounded quotient. -/
def Close (B : Nat → Bool) (d K : Nat) :=
  ∀ n, B n = true → ∃ m, B m = true ∧ n/d ≤ m+K ∧ m ≤ n/d+K

def Isolated (B : Nat → Bool) (d : Nat) :=
  ∀ K A, ∃ n, A < n ∧ B n = true ∧
    ∀ m, n/d ≤ m+K → m ≤ n/d+K → B m = false

theorem Projects.close (p : Projects B d K) : Close B d K := by
  intro n hit
  obtain ⟨m,lo,hi,q⟩ := p n hit
  exact ⟨m,q,by omega,hi⟩

theorem not_close_iff : (¬ ∃ K, Close B d K) ↔ Isolated B d := by
  constructor
  · intro no K A
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨K+A,?_⟩
    intro n hit
    by_cases early : n ≤ A
    · exact ⟨n,hit,Nat.le_trans (Nat.div_le_self _ _) (Nat.le_add_right _ _),
        by have := Nat.zero_le (n/d); omega⟩
    apply Classical.byContradiction
    intro miss
    exact bad ⟨n,by omega,hit,fun m lo hi =>
      Bool.eq_false_iff.mpr (fun yes => miss ⟨m,yes,by omega,by omega⟩)⟩
  rintro far ⟨K,h⟩
  obtain ⟨n,_,hit,miss⟩ := far K 0
  obtain ⟨m,yes,lo,hi⟩ := h n hit
  rw [miss _ lo hi] at yes
  contradiction

theorem Isolated.late (gap : Isolated B d) : Late B := by
  intro A
  obtain ⟨n,lo,hit,_⟩ := gap 0 A
  exact ⟨n,by omega,hit⟩

private theorem halves (hd : 1 < d) (le : x ≤ y+2*R) : x/d ≤ y/d+R := by
  have pos : 0 < d := by omega
  have top := Nat.lt_mul_div_succ y pos
  have widen := Nat.mul_le_mul_right R (show 2 ≤ d by omega)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm _ d,
    show (y/d+R).succ = y/d+1+R by omega,Nat.mul_add]
  omega

private def Near (B : Nat → Bool) (R x : Nat) :=
  ∃ m, B m = true ∧ x ≤ m+2*R ∧ m ≤ x+2*R

private theorem Near.project (h : Near B R x) (hd : 1 < d) (p : Close B d K)
    (le : K ≤ R) : Near B R (x/d) := by
  obtain ⟨n,yes,lo,hi⟩ := h
  obtain ⟨m,hit,l,u⟩ := p n yes
  have a := halves hd lo
  have b := halves hd hi
  exact ⟨m,hit,by omega,by omega⟩

private theorem Near.power (h : Near B R x) (hd : 1 < d) (p : Close B d K)
    (le : K ≤ R) (i : Nat) : Near B R (x/d^i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
    exact ih.project hd p le

/-- A common preliminary error bound along all paths, independent of
how many projections have been used. -/
theorem bounded_of_close (late : Late B) (ha : 1 < a) (hb : 1 < b)
    (free : Independent a b) (first : Close B a K) (second : Close B b L) :
    Bounded B (4*max K L) := by
  let R := max K L
  have left (p : Nat) (hp : 0 < p) : Near B R p := by
    obtain ⟨T,cover⟩ := free.cover ha hb hp
    obtain ⟨n,large,hit⟩ := late T
    obtain ⟨d,⟨i,j,eq⟩,lo,hi⟩ := cover _ large
    have pd : 0 < d := by
      rw [eq]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have low := (Nat.le_div_iff_mul_le pd).mpr lo
    have up := (Nat.div_lt_iff_lt_mul pd).mpr hi
    have near : Near B R n := ⟨n,hit,by omega,by omega⟩
    rw [show p = n/d by omega,eq,← Nat.div_div_eq_div_mul]
    exact (near.power ha first (Nat.le_max_left _ _) i).power hb second (Nat.le_max_right _ _) j
  have around (p : Nat) : Near B R p := by
    by_cases z : p = 0
    · rw [z,← Nat.div_eq_of_lt ha]
      exact (left 1 (by decide)).project ha first (Nat.le_max_left _ _)
    exact left _ (by omega)
  intro n
  obtain ⟨m,hit,lo,hi⟩ := around (n+2*R)
  exact ⟨m,by omega,by unfold R at *; omega,hit⟩

theorem bounded_of_independent (late : Late B) (ha : 1 < a) (hb : 1 < b)
    (free : Independent a b) (first : Projects B a K) (second : Projects B b L) :
    Bounded B (min (a*K/(a-1)) (b*L/(b-1))) := by
  have h := bounded_of_close late ha hb free first.close second.close
  by_cases e : a*K/(a-1) ≤ b*L/(b-1)
  · rw [Nat.min_eq_left e]
    exact h.tighten ha first
  rw [Nat.min_eq_right (Nat.le_of_not_ge e)]
  exact h.tighten hb second

/-- To allow a hit on the left as well, first move the target K
positions to the right. -/
theorem Bounded.improve_close (h : Bounded B R) (hd : 1 < d) (p : Close B d K) :
    Bounded B (R/d+2*K) := by
  intro x
  obtain ⟨n,lo,hi,hit⟩ := h (d*(x+K))
  obtain ⟨m,yes,low,up⟩ := p _ hit
  have pos : 0 < d := by omega
  have left : x+K ≤ n/d := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  have right : n/d ≤ (d*(x+K)+R)/d := Nat.div_le_div_right hi
  rw [Nat.add_comm (d*(x+K)),Nat.add_mul_div_left _ _ pos] at right
  exact ⟨m,by omega,by omega,yes⟩

theorem Bounded.tighten_close (h : Bounded B R) (hd : 1 < d) (p : Close B d K) :
    Bounded B (d*(2*K)/(d-1)) := by
  induction R using Nat.strongRecOn with
  | ind R ih =>
    by_cases le : R ≤ d*(2*K)/(d-1)
    · exact h.widen le
    have strict := (Nat.div_lt_iff_lt_mul (by omega : 0 < d-1)).mp
      (Nat.lt_of_not_ge le)
    have small : R/d+2*K < R := by
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      rw [Nat.add_mul,Nat.mul_comm (2*K) d]
      have eq : R*d = R*(d-1)+R := by
        rw [← Nat.mul_succ,show (d-1).succ = d by omega]
      have := Nat.div_mul_le_self R d
      omega
    exact ih _ small (h.improve_close hd p)

theorem bounded_of_independent_close (late : Late B) (ha : 1 < a) (hb : 1 < b)
    (free : Independent a b) (first : Close B a K) (second : Close B b L) :
    Bounded B (min (a*(2*K)/(a-1)) (b*(2*L)/(b-1))) := by
  have h := bounded_of_close late ha hb free first second
  by_cases e : a*(2*K)/(a-1) ≤ b*(2*L)/(b-1)
  · rw [Nat.min_eq_left e]
    exact h.tighten_close ha first
  rw [Nat.min_eq_right (Nat.le_of_not_ge e)]
  exact h.tighten_close hb second

/-- Sharp simultaneous examples, one for each m. The true positions
are precisely the integers congruent to 6m modulo 12m+1. -/
theorem close_sharp (m : Nat) :
    ∃ B, Late B ∧ Close B 2 (3*m) ∧ Close B 3 (4*m) ∧
      ∀ r, Bounded B r ↔ 12*m ≤ r := by
  let T := 12*m+1
  let B := fun n => decide (n%T = 6*m)
  have pos : 0 < T := by unfold T; omega
  have spec (n : Nat) : B n = true ↔ ∃ z, n = T*z+6*m := by
    simp only [B,decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨n/T,by rw [← h,Nat.div_add_mod]⟩
    rintro ⟨z,rfl⟩
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold T; omega)]
  have wait : Bounded B (12*m) := by
    intro n
    have low := Nat.div_add_mod (n+6*m) T
    have hi := Nat.mod_lt (n+6*m) pos
    refine ⟨T*((n+6*m)/T)+6*m,?_,?_,(spec _).mpr ⟨_,rfl⟩⟩
    all_goals unfold T at *; omega
  refine ⟨B,(bounded_iff_rules.mp ⟨_,wait⟩).1,?_,?_,?_⟩
  · intro n hit
    obtain ⟨z,rfl⟩ := (spec _).mp hit
    refine ⟨T*(z/2)+6*m,(spec _).mpr ⟨_,rfl⟩,?_⟩
    have lo := Nat.mul_le_mul_left T (by omega : 2*(z/2) ≤ z)
    have hi := Nat.mul_le_mul_left T (by omega : z ≤ 2*(z/2)+1)
    rw [Nat.mul_left_comm] at lo
    rw [Nat.mul_succ,Nat.mul_left_comm] at hi
    unfold T at *
    omega
  · intro n hit
    obtain ⟨z,rfl⟩ := (spec _).mp hit
    refine ⟨T*(z/3)+6*m,(spec _).mpr ⟨_,rfl⟩,?_⟩
    have lo := Nat.mul_le_mul_left T (by omega : 3*(z/3) ≤ z)
    have hi := Nat.mul_le_mul_left T (by omega : z ≤ 3*(z/3)+2)
    rw [Nat.mul_left_comm] at lo
    rw [Nat.mul_add,Nat.mul_left_comm] at hi
    unfold T at *
    omega
  intro r
  refine ⟨?_,wait.widen⟩
  intro h
  obtain ⟨n,lo,hi,hit⟩ := h (6*m+1)
  obtain ⟨z,rfl⟩ := (spec _).mp hit
  have hz : 0 < z := by
    by_cases e : z = 0
    · rw [e,Nat.mul_zero] at lo; omega
    omega
  have := Nat.le_mul_of_pos_right T hz
  unfold T at *
  omega

theorem isolated_iff (ha : 1 < a) (hb : 1 < b) (free : Independent a b) :
    (Late B ∧ ¬ ∃ r, Bounded B r) ↔ Isolated B a ∨ Isolated B b := by
  constructor
  · rintro ⟨late,no⟩
    rw [← not_close_iff,← not_close_iff]
    by_cases first : ∃ K, Close B a K
    · obtain ⟨K,f⟩ := first
      right
      rintro ⟨L,s⟩
      exact no ⟨_,bounded_of_close late ha hb free f s⟩
    exact .inl first
  rintro (h|h)
  · exact ⟨h.late,fun ⟨_,bound⟩ => not_close_iff.mpr h ⟨_,(bound.projects a).close⟩⟩
  exact ⟨h.late,fun ⟨_,bound⟩ => not_close_iff.mpr h ⟨_,(bound.projects b).close⟩⟩

/-- An empty-block rule gives a bounded two-sided projected error at
the power corresponding to the difference of suffix lengths. -/
theorem Expands.close (h : Expands B b k l A) (hb : 1 < b) (lt : k < l) :
    Close B (b^(l-k)) ((A+1)*b^l) := by
  intro n hit
  let p := n/b^l
  let d := b^(l-k)
  have large : 0 < b^l := Nat.pow_pos (by omega)
  have small : 0 < b^k := Nat.pow_pos (by omega)
  have hi : n < (p+1)*b^l := (Nat.div_lt_iff_lt_mul large).mp (Nat.lt_succ_self _)
  have lo : p*b^l ≤ n := Nat.div_mul_le_self _ _
  by_cases early : p ≤ A
  · have e : (p+1)*b^l ≤ (A+1)*b^l := Nat.mul_le_mul_right _ (Nat.succ_le_succ early)
    exact ⟨n,hit,Nat.le_trans (Nat.div_le_self _ _) (Nat.le_add_right _ _),
      by have := Nat.zero_le (n/b^(l-k)); omega⟩
  have some_hit : ∃ t, t < b^k ∧ B (b^k*p+t) = true := by
    apply Classical.byContradiction
    intro miss
    have empty : EmptyBlock B b p k := fun t ht =>
      Bool.eq_false_iff.mpr fun yes => miss ⟨t,ht,yes⟩
    rw [Nat.succ_mul] at hi
    rw [Nat.mul_comm p] at hi lo
    have bad := h p (by omega) empty (n-b^l*p) (by omega)
    rw [Nat.add_sub_of_le lo,hit] at bad
    contradiction
  obtain ⟨t,ht,yes⟩ := some_hit
  have quotient : n/d/b^k = p := by
    unfold d p
    rw [Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega : k ≤ l)]
  have up : n/d < (p+1)*b^k := (Nat.div_lt_iff_lt_mul small).mp (by omega)
  have low : p*b^k ≤ n/d := (Nat.le_div_iff_mul_le small).mp (by omega)
  have enough : b^k ≤ (A+1)*b^l := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_of_lt lt))
    (Nat.le_mul_of_pos_left (b^l) (Nat.succ_pos A))
  rw [Nat.succ_mul,Nat.mul_comm p] at up
  rw [Nat.mul_comm p] at low
  exact ⟨_,yes,by change n/d ≤ _; omega,by change _ ≤ n/d+_; omega⟩

theorem bounded_iff_independent_rules (ha : 1 < a) (hb : 1 < b) (free : Independent a b) :
    (∃ r, Bounded B r) ↔ Late B ∧ ScaleRule B a ∧ ScaleRule B b := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨(bounded_iff_rules.mp ⟨r,h⟩).1,h.scale_rule ha,h.scale_rule hb⟩
  rintro ⟨late,⟨i,j,_,ij,f⟩,⟨k,l,_,kl,g⟩⟩
  have pi : 0 < j-i := by omega
  have pk : 0 < l-k := by omega
  exact ⟨_,bounded_of_close late (Nat.pow_lt_pow_right ha pi) (Nat.pow_lt_pow_right hb pk)
    (free.powers pi pk) (f.close ha ij) (g.close hb kl)⟩

/-- Every positive power of a single fixed base has arbitrarily late
hits with arbitrarily large empty neighbourhoods of their quotients. -/
def IsolatedPowers (B : Nat → Bool) (d : Nat) := ∀ i, 0 < i → Isolated B (d^i)

theorem IsolatedPowers.first (h : IsolatedPowers B d) : Isolated B d := by
  simpa using h 1 (by decide)

theorem IsolatedPowers.splits (h : IsolatedPowers B d) (hd : 1 < d)
    {i : Nat} (hi : 0 < i) : Splits B (d^i) := by
  apply not_rule_iff.mp
  rintro ⟨k,l,A,lt,rule⟩
  have big : 1 < d^i := Nat.pow_lt_pow_right hd hi
  have p := rule.close big lt
  rw [← Nat.pow_mul] at p
  exact not_close_iff.mpr (h _ (Nat.mul_pos hi (by omega : 0 < l-k))) ⟨_,p⟩

theorem isolated_powers_iff (ha : 1 < a) (hb : 1 < b) (free : Independent a b) :
    (Late B ∧ ¬ ∃ r, Bounded B r) ↔ IsolatedPowers B a ∨ IsolatedPowers B b := by
  constructor
  · intro h
    by_cases yes : IsolatedPowers B a
    · exact .inl yes
    obtain ⟨i,bad⟩ := Classical.not_forall.mp yes
    obtain ⟨pi,no⟩ := Classical.not_imp.mp bad
    right
    intro j pj
    exact ((isolated_iff (Nat.pow_lt_pow_right ha pi) (Nat.pow_lt_pow_right hb pj)
      (free.powers pi pj)).mp h).resolve_left no
  rintro (left|right)
  · exact (isolated_iff ha hb free).mpr (.inl left.first)
  exact (isolated_iff ha hb free).mpr (.inr right.first)

/-- All bases admitting a bounded two-sided projection at some power
must be pairwise multiplicatively dependent in the intermediate case. -/
theorem dependence_of_close (late : Late B) (no : ¬ ∃ r, Bounded B r)
    (ha : 1 < a) (hb : 1 < b) {i j : Nat} (hi : 0 < i) (hj : 0 < j)
    (u : Close B (a^i) K) (v : Close B (b^j) L) :
    ∃ m n : Nat, 0 < m ∧ 0 < n ∧ a^m = b^n := by
  apply Classical.byContradiction
  intro independent
  have free : Independent a b := fun m n hm hn eq => independent ⟨m,n,hm,hn,eq⟩
  exact no ⟨_,bounded_of_close late (Nat.pow_lt_pow_right ha hi)
    (Nat.pow_lt_pow_right hb hj) (free.powers hi hj) u v⟩

end IMark.Gaps
