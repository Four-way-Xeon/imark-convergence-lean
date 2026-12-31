import IMark.Research.TernaryAutomatic
import IMark.Research.ComplexityAutomatic

/-!
# Long valuation blocks despite sparse errors

A rule indexed by two primes may be corrupted on an exceptional set
of lower density zero. We first find arbitrarily late points whose
first D multiples all avoid that set within any prescribed distance.
This lets us follow every exact division by 2 or 3 inside a long
window, including all stages down to the coprime core.
-/

namespace IMark.Long.GrowthBits

open IMark.Ternary (LowerDensity tally)
open IMark.Pair (bit double triple)
open Complexity

variable {P : Nat → Prop} {B D W L A t m d : Nat}

/-- The whole radius-W neighbourhood of each of the first D
positive multiples of B is disjoint from P. -/
def Clear (P : Nat → Prop) (B D W : Nat) : Prop :=
  ∀ a, 0 < a → a ≤ D → ∀ y, a*B ≤ y+W → y ≤ a*B+W → ¬ P y

private def forbidden (D W : Nat) (ys : List Nat) :=
  ys.flatMap fun y =>
    (List.range (D+1)).flatMap fun d =>
      (List.range (2*W+1)).map fun j => (y+j-W)/d

private theorem size (D W : Nat) (ys : List Nat) :
    (forbidden D W ys).length = (D+1)*(2*W+1)*ys.length := by
  simp only [forbidden,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat]
  ac_rfl

/-- Simultaneous avoidance at finitely many scales from the failure of
positive lower density. No bound on the upper density is needed. -/
theorem avoid [DecidablePred P] (sparse : ¬ LowerDensity P) (D W L : Nat) :
    ∃ B, L ≤ B ∧ Clear P B D W := by
  apply Classical.byContradiction
  intro hit
  apply sparse
  let c := (D+1)*(2*W+1)
  have pc : 0 < c := Nat.mul_pos (by omega) (by omega)
  refine ⟨2*(D+1)*c,(D+1)*(W+2*L+2),Nat.mul_pos (by omega) pc,?_⟩
  intro N hN
  let q := N/(D+1)
  have hq : W+2*L+2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < D+1)).mpr
    (by rw [Nat.mul_comm]; exact hN)
  have lim : (D+1)*q ≤ N := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let ys := (List.range N).filter fun y => decide (P y)
  have cover : List.range q ⊆ List.range L ++ forbidden D W ys := by
    intro B hB
    have hb := List.mem_range.mp hB
    rw [List.mem_append]
    by_cases small : B < L
    · exact .inl (List.mem_range.mpr small)
    right
    have bad : ¬ Clear P B D W := fun e => hit ⟨B,by omega,e⟩
    obtain ⟨a,bad⟩ := Classical.not_forall.mp bad
    obtain ⟨ha,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨had,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨y,bad⟩ := Classical.not_forall.mp bad
    obtain ⟨lo,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨hi,hy⟩ := Classical.not_imp.mp bad
    have le := Nat.mul_le_mul had (Nat.le_of_lt hb)
    have lt : y < N := by rw [Nat.succ_mul] at lim; omega
    exact List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr lt,
      decide_eq_true (Classical.byContradiction hy)⟩,List.mem_flatMap.mpr
      ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨a*B+W-y,
        List.mem_range.mpr (by omega),by
          rw [show y+(a*B+W-y)-W = a*B by omega, Nat.mul_div_cancel_left _ ha]⟩⟩⟩
  have bound := List.nodup_range.length_le_of_subset cover
  rw [List.length_range,List.length_append,List.length_range,size] at bound
  have sub : q+1 ≤ 2*(c*tally P N) := by
    change q ≤ L+c*tally P N at bound
    omega
  have lt : N < (D+1)*(q+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < D+1)).mp (Nat.lt_succ_self q)
  apply Nat.le_trans (Nat.le_of_lt lt)
  apply Nat.le_trans (Nat.mul_le_mul_left _ sub)
  exact Nat.le_of_eq (by ac_rfl)

variable {f : Nat → Nat} {c : Bool → Nat}

/-- A local two-symbol rule. Use the first symbol on a coprime core.
If there are exact divisions, a common symbol at every quotient forces
the other symbol at the parent. Inconsistent quotients are unrestricted. -/
def Rule (f : Nat → Nat) (c : Bool → Nat) (m : Nat) : Prop :=
  ∀ b : Bool, (¬ 2 ∣ m → ¬ 3 ∣ m → b = false) →
    (2 ∣ m → f (m/2) = c (!b)) → (3 ∣ m → f (m/3) = c (!b)) → f m = c b

/-- Arbitrarily late, arbitrarily long exact copies of the two-prime
word with symbols renamed by c. -/
def Copies (f : Nat → Nat) (c : Bool → Nat) : Prop :=
  ∀ L R, ∃ x, R ≤ x ∧ ∀ i < L, f (x+i) = c (bit (x+i))

/-- At the coefficients that can occur under exact division the
whole length-L interval obeys the local rule. -/
def Grid (f : Nat → Nat) (c : Bool → Nat) (B L : Nat) : Prop :=
  ∀ A, A ∣ 6^L → 6 ∣ A → ∀ t, 0 < t → t ≤ L → Rule f c (A*B+t)

private theorem descend (hd : d = 2 ∨ d = 3) (ht : 0 < t)
    (hA : 6^t ∣ A) (hm : d ∣ A*B+t) :
    (A*B+t)/d = A/d*B+t/d ∧ 0 < t/d ∧ t/d < t ∧ 6^(t/d) ∣ A/d ∧ A/d ∣ A := by
  have hd' : d ∣ 6 := by rcases hd with rfl|rfl <;> decide
  have hdA : d ∣ A := Nat.dvd_trans hd' (Nat.dvd_trans
    (by simpa using Nat.pow_dvd_pow 6 (show 1 ≤ t from ht)) hA)
  have hdt := (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hdA B)).mp hm
  have hlt : t/d < t := Nat.div_lt_self ht (by omega)
  refine ⟨?_,Nat.div_pos (Nat.le_of_dvd ht hdt) (by omega),hlt,?_,?_⟩
  · rw [Nat.add_comm,← Nat.mul_div_cancel' hdA, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by omega),
      Nat.mul_div_cancel_left _ (by omega),Nat.add_comm]
  · apply Nat.dvd_div_of_mul_dvd
    apply Nat.dvd_trans _ (Nat.dvd_trans (Nat.pow_dvd_pow 6 hlt) hA)
    rw [Nat.pow_succ, Nat.mul_comm (6^(t/d))]
    exact Nat.mul_dvd_mul_right hd' _
  · exact ⟨d,by rw [Nat.mul_comm, Nat.mul_div_cancel' hdA]⟩

/-- Exact evaluation by induction on the offset, not on the large
ambient index. Every quotient reached still belongs to the grid. -/
theorem Grid.exact (g : Grid f c B L) (hB : 12 ≤ B) (hA : A ∣ 6^L)
    (ht : 0 < t) (hl : t ≤ L) (power : 6^t ∣ A) :
    f (A*B+t) = c (bit (A*B+t)) := by
  induction t using Nat.strongRecOn generalizing A with
  | ind t ih =>
    have h6 : 6 ∣ A := Nat.dvd_trans
      (by simpa using Nat.pow_dvd_pow 6 (show 1 ≤ t from ht)) power
    have lower := Nat.le_mul_of_pos_left B (Nat.pos_of_dvd_of_pos hA (Nat.pow_pos (by decide)))
    apply g A hA h6 t ht hl
    · intro h₂ h₃
      rw [bit]
      simp [h₂,h₃,show A*B+t ≠ 5 by omega,show A*B+t ≠ 11 by omega]
    · intro hd
      obtain ⟨eq,pos,lt,div,sub⟩ := descend (.inl rfl) ht power hd
      have flip := double (show 0 < (A*B+t)/2 by omega)
      rw [Nat.mul_div_cancel' hd] at flip
      rw [flip,Bool.not_not,eq]
      exact ih _ lt (Nat.dvd_trans sub hA) pos (by omega) div
    · intro hd
      obtain ⟨eq,pos,lt,div,sub⟩ := descend (.inr rfl) ht power hd
      have flip := triple (show 0 < (A*B+t)/3 by omega)
      rw [Nat.mul_div_cancel' hd] at flip
      rw [flip,Bool.not_not,eq]
      exact ih _ lt (Nat.dvd_trans sub hA) pos (by omega) div

theorem copies_of_grids
    (grids : ∀ L R, ∃ B, R ≤ B ∧ Grid f c B L) : Copies f c := by
  intro L R
  obtain ⟨B,hB,g⟩ := grids L (R+12)
  have le := Nat.le_mul_of_pos_left B (Nat.pow_pos (n := L) (by decide : 0 < 6))
  refine ⟨6^L*B+1,by omega,?_⟩
  intro i hi
  rw [Nat.add_assoc]
  exact g.exact (by omega) (Nat.dvd_refl _) (by omega) (by omega) (Nat.pow_dvd_pow _ (by omega))

/-- Lower density zero of the exceptional set suffices for exact
copies, even if the rule fails at infinitely many positions. -/
theorem copies_of_sparse [DecidablePred P] (sparse : ¬ LowerDensity P)
    (rule : ∀ m, ¬ P m → Rule f c m) : Copies f c := by
  apply copies_of_grids
  intro L R
  obtain ⟨B,hB,g⟩ := avoid sparse (6^L) L R
  refine ⟨B,hB,?_⟩
  intro A hA _ t _ ht
  have pp : 0 < 6^L := Nat.pow_pos (by decide)
  exact rule _ (g A (Nat.pos_of_dvd_of_pos hA pp) (Nat.le_of_dvd pp hA) _ (by omega) (by omega))

variable {n b u v : Nat}

/-- A stretch of n² consecutive starts, after any chosen cutoff,
all have distinct length-54n factors. -/
theorem Copies.many (h : Copies f c) (inj : ∀ {a b}, c a = c b → a = b)
    (hn : 0 < n) (R : Nat) : ∃ x, R ≤ x ∧
      ∀ i j, i < j → j < n^2 → ¬ ∀ r < 54*n, f (x+i+r) = f (x+j+r) := by
  obtain ⟨x,hx,word⟩ := h (n^2+54*n) (R+108*n)
  refine ⟨x,by omega,?_⟩
  intro i j lt upper he
  have same : PairExample.Same (x+i) (x+j) (54*n) := by
    intro r hr
    have e := he r hr
    rw [Nat.add_assoc, Nat.add_assoc x j, word _ (by omega),word (j+r) (by omega)] at e
    rw [Nat.add_assoc, Nat.add_assoc x j]
    exact inj e
  have := same.separation hn (by omega) (by omega)
  omega

/-- Sampling a game at any positive stride d scales the witnessing
factor length by d. No assumption is made on the other residues. -/
theorem Copies.many_blocks (h : Copies (fun x => value u v (d*x)) c)
    (inj : ∀ {a b}, c a = c b → a = b) (hd : 0 < d) (hL : d*(54*n) ≤ L) :
    n^2 ≤ factorCount u v L := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨x,_,different⟩ := h.many inj (n := n) (by omega) 0
  let key (i : Nat) := blockId u v L (d*(x+i))
  have nd : ((List.range (n^2)).map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at hi hj
    intro he
    apply different i j hij hj
    intro r hr
    have e := blockId_eq_iff.mp he (d*r)
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hr hd) hL)
    simpa only [Nat.mul_add] using e
  have hs : (List.range (n^2)).map key ⊆ dictionary u v L := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact mem_dictionary.mpr ⟨d*(x+i), rfl⟩
  simpa [factorCount] using nd.length_le_of_subset hs

private theorem fit {P N m : Nat} (hm : 0 < m) (big : (2*(N+1)*m)*m < P) :
    ∃ n, 0 < n ∧ m*n ≤ P ∧ P*(N+1) < n^2 := by
  let n := P/m
  have lo : 2*(N+1)*m ≤ n := (Nat.le_div_iff_mul_le hm).mpr (Nat.le_of_lt big)
  have np : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hm) lo
  have small : P < (n+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self n)
  have lt := Nat.lt_of_lt_of_le small (Nat.mul_le_mul_right m (by omega : n+1 ≤ 2*n))
  refine ⟨n,np,by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _,?_⟩
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < N+1))
  rw [Nat.pow_two,show 2*n*m*(N+1) = (2*(N+1)*m)*n by ac_rfl]
  exact Nat.mul_le_mul_right _ lo

/-- No base-b machine can output a word having these copies on
any positive stride. We exhibit N+1 aligned blocks that would have
to begin in different states of an N-state machine. -/
theorem Copies.not_automatic (h : Copies (fun x => f (d*x)) c)
    (inj : ∀ {a b}, c a = c b → a = b) (hd : 0 < d) (hb : 1 < b) :
    ¬ Automatic b f := by
  rintro ⟨N,⟨M⟩⟩
  let k := 2*(N+1)*(d*54)*(d*54)
  let P := b^k
  have hp : 0 < P := Nat.pow_pos (by omega)
  obtain ⟨n,hn,le,lt⟩ := fit (N := N) (by omega : 0 < d*54)
    (show k < P from Nat.lt_pow_self hb)
  obtain ⟨x,_,different⟩ := h.many inj hn 0
  let q := x/P+1
  let j (i : Nat) := P-x%P+P*i
  have start (i : Nat) : x+j i = P*(q+i) := by
    have rem := Nat.mod_lt x hp
    have eq := Nat.div_add_mod x P
    unfold q j
    rw [Nat.mul_add, Nat.mul_succ]
    omega
  let key (i : Nat) := (M.state (d*(q+i))).val
  have nd : ((List.range (N+1)).map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i l hi hl hil
    simp only [List.getElem_map,List.getElem_range]
    simp only [List.length_map,List.length_range] at hi hl
    intro he
    have h₁ : j i < j l := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hil hp) _
    have h₂ : j l < n^2 := by
      have up := Nat.mul_le_mul_left P (show l ≤ N by omega)
      rw [Nat.mul_succ] at lt
      unfold j
      omega
    apply different _ _ h₁ h₂
    intro r hr
    have low : d*r < b^k := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hr hd)
      (by rw [← Nat.mul_assoc]; exact le)
    have qp : 0 < q := Nat.succ_pos _
    have e := M.aligned_blocks hb (Nat.mul_pos hd (by omega : 0 < q+i))
      (Nat.mul_pos hd (by omega : 0 < q+l)) (Fin.ext he) low
    rw [start, start, Nat.mul_add d (P*(q+i)),Nat.mul_add d (P*(q+l)),
      Nat.mul_left_comm d P, Nat.mul_left_comm d P]
    exact e
  have sub : (List.range (N+1)).map key ⊆ List.range N := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (M.state _).isLt
  have bound := nd.length_le_of_subset sub
  simp at bound
  omega

/-- An arbitrary word obeying the two-symbol rule on a positive
stride up to errors of lower density zero is nonautomatic in every
integer base. The errors are counted in the stride index. -/
theorem not_automatic_of_sparse [DecidablePred P] (sparse : ¬ LowerDensity P)
    (rule : ∀ m, ¬ P m → Rule (fun x => f (d*x)) c m)
    (inj : ∀ {a b}, c a = c b → a = b) (hd : 0 < d) (hb : 1 < b) :
    ¬ Automatic b f :=
  (copies_of_sparse sparse rule).not_automatic inj hd hb

end IMark.Long.GrowthBits
