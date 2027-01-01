import IMark.Research.RayWeightSpacing
import IMark.Research.ComplexityGapGraph

/-!
# Quadratic state bound and many disjoint prediction errors

Take K+1 disjoint aligned blocks in an interval of length n², with
n=14560bK+1. No two correctly predicted blocks can have the same
prefix state. Thus an N-state predictor makes at least K+1−N errors.
At K=N this improves the quartic threshold to quadratic. At K=2N
it gives order N errors, all on the same column modulo five.
-/

namespace IMark.Long.OffsetGrid.WeightPair

open Rank GrowthWeight Complexity

variable {u v b N a n B K x : Nat} {f F : Nat → Nat}

def scale (b K : Nat) := 14560*b*K+1
def limit (b K : Nat) := 400000000*(scale b K)^2

/-- The error is required to occur at a tested site, with true value 1 or 2. -/
def Error (u v a : Nat) (f F : Nat → Nat) (m : Nat) :=
  m%5=a%5 ∧ (value u v m=1 ∨ value u v m=2) ∧ F m ≠ f (value u v m)

private theorem budget (h : 0 < K) (e : n=scale b K) (near : B ≤ b*(455*n)) :
    30*B*K+2*B < n^2 := by
  have cap : B ≤ B*K := Nat.le_mul_of_pos_right _ h
  have upper := Nat.mul_le_mul_right K near
  have eq : 32*(b*(455*n)*K)=14560*b*K*n := by
    rw [show 14560=32*455 by decide];ac_rfl
  have big := Nat.mul_lt_mul_of_pos_right (show 14560*b*K<n by rw [e];exact Nat.lt_succ_self _)
    (by rw [e];exact Nat.succ_pos _ : 0 < n)
  rw [Nat.pow_two,Nat.mul_assoc 30 B K]
  omega

private theorem positions (a : Nat) (cap : 30*B*K+2*B < n^2) (wide : 0 < B) :
    ∃ start : Nat → Nat, (∀ i, 0 < start i) ∧
      (∀ i, i ≤ K → a < B*start i ∧ B*start i+B ≤ a+n^2) ∧
      ∀ i j, i < j → B*start i+B ≤ B*start j ∧ B*start j-B*start i=30*B*(j-i) := by
  let p := a/B+1
  have lo : a < B*p := Nat.lt_mul_div_succ a (by omega)
  have hi : B*p ≤ a+B := by unfold p;rw [Nat.mul_succ];have := Nat.mul_div_le a B;omega
  have e (i : Nat) : B*(p+30*i)=B*p+30*B*i := by
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm B 30]
  refine ⟨fun i => p+30*i,fun i => Nat.add_pos_left (Nat.succ_pos _) _,?_,?_⟩
  · intro i top
    dsimp only
    rw [e]
    have := Nat.mul_le_mul_left (30*B) top
    omega
  intro i j lt
  dsimp only
  rw [e,e]
  have grow := Nat.mul_le_mul_left (30*B) lt
  rw [Nat.mul_succ] at grow
  refine ⟨by omega,?_⟩
  rw [show B*p+30*B*j-(B*p+30*B*i)=30*B*j-30*B*i by omega,← Nat.mul_sub]

private theorem conflict {t : Nat} (g : Star u v) (hb : 1 < b) (M : DigitMachine b N F)
    (sep : f 1 ≠ f 2) (room : Large u v a n) (hn : 0 < n)
    {p q k : Nat} (pp : 0 < p) (pq : 0 < q) (same : M.state p=M.state q)
    (wide : 455*t < b^k) (tn : t ≤ n) (thin : Thin (b^k*q-b^k*p) t) (low : a < b^k*p) (cap : b^k*q+b^k ≤ a+n^2)
    (lt : b^k*p+b^k ≤ b^k*q) (div : 30 ∣ b^k*q-b^k*p) :
    (∃ m, b^k*p ≤ m ∧ m < b^k*p+b^k ∧ Error u v a f F m) ∨
    (∃ m, b^k*q ≤ m ∧ m < b^k*q+b^k ∧ Error u v a f F m) := by
  let L := b^k*p
  let R := b^k*q
  let e := (a+5-L%5)%5
  have rem : (L+e)%5=a%5 := by unfold e;omega
  have hi : L+e ≤ a+n^2 := by unfold L e;omega
  obtain ⟨m,l,h,t,d⟩ := separate_thin g room hn (by omega) hi rem thin tn (by omega) div
  have small : m-L < b^k := by unfold e at h;omega
  have out := M.aligned_blocks hb pp pq same small
  rw [show b^k*p+(m-L)=m by unfold L at *;omega,
    show b^k*q+(m-L)=m+(R-L) by unfold L R at *;omega] at out
  have lq : m+(R-L) < R+b^k := by unfold L R at *;omega
  by_cases wrong : F m ≠ f (value u v m)
  · exact .inl ⟨m,by unfold L at *;omega,by unfold L at *;omega,t,by grind,wrong⟩
  refine .inr ⟨m+(R-L),by unfold L R at *;omega,lq,?_,?_,?_⟩
  · unfold R L;omega
  · unfold R L;grind
  intro correct
  have eq : f (value u v m)=f (value u v (m+(R-L))) := by
    rw [← correct,← out]
    exact Eq.symm (Classical.byContradiction wrong)
  unfold L R at eq
  rcases d with ⟨left,right⟩|⟨left,right⟩ <;> rw [left,right] at eq
  · exact sep eq
  exact sep eq.symm

/-- Prefix packing with separate room and search widths. -/
theorem count_on {k t : Nat} (g : Star u v) (hb : 1 < b) (M : DigitMachine b N F)
    (sep : f 1 ≠ f 2) (room : Large u v a n) (hn : 0 < n)
    (wide : 455*t < b^k) (tn : t ≤ n) (cap : 30*b^k*K+2*b^k < n^2)
    (thin : ∀ d, 0 < d → d ≤ K → Thin (30*b^k*d) t) :
    ∃ errors : List Nat, errors.Nodup ∧ K+1 ≤ errors.length+N ∧
      ∀ m ∈ errors, a < m ∧ m < a+n^2 ∧ Error u v a f F m := by
  classical
  let B := b^k
  obtain ⟨s,ps,range,apart⟩ := positions a cap (by omega : 0 < b^k)
  let Miss (i m : Nat) := B*s i ≤ m ∧ m < B*s i+B ∧ Error u v a f F m
  let Bad (i : Nat) := ∃ m, Miss i m
  let indices := List.range (K+1)
  let qs := indices.filter (fun i => decide (¬Bad i))
  let es := indices.filter (fun i => decide (Bad i))
  have small {i : Nat} (h : i ∈ indices) : i ≤ K := by
    exact Nat.le_of_lt_succ (List.mem_range.mp h)
  let tag (i : Nat) := (M.state (s i)).val
  have unique : (qs.map tag).Nodup := by
    have strict : qs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply strict.imp_of_mem
    intro i j hi hj lt e
    obtain ⟨mi,gi⟩ := List.mem_filter.mp hi
    obtain ⟨mj,gj⟩ := List.mem_filter.mp hj
    have diff := (apart i j lt).2
    have hit := conflict g hb M sep room hn (ps i) (ps j) (Fin.ext e) wide tn
      (by rw [diff];exact thin (j-i) (by omega) (by have := small mj;omega))
      (range i (small mi)).1 (range j (small mj)).2 (apart i j lt).1
      (by rw [diff, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _)
    simp only [decide_eq_true_eq] at gi gj
    exact hit.elim gi gj
  have sub : qs.map tag ⊆ List.range N := by
    intro z mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (M.state _).isLt
  have bound : qs.length ≤ N := by simpa using unique.length_le_of_subset sub
  have sum : es.length+qs.length=K+1 := by
    have partition (l : List Nat) : (l.filter (fun i => decide (Bad i))).length+
        (l.filter (fun i => decide (¬Bad i))).length=l.length := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        by_cases h : Bad i <;> simp [h] at ih ⊢ <;> omega
    exact (partition indices).trans List.length_range
  let pick (i : Nat) := if h : Bad i then Classical.choose h else 0
  have picked (i : Nat) (mem : i ∈ es) : Miss i (pick i) := by
    have h : Bad i := of_decide_eq_true (List.mem_filter.mp mem).2
    unfold pick
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨es.map pick,?_,by rw [List.length_map];omega,?_⟩
  · have strict : es.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply strict.imp_of_mem
    intro i j hi hj lt
    have left := (picked i hi).2.1
    have right := (picked j hj).1
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le left (Nat.le_trans (apart i j lt).1 right))
  intro m mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  obtain ⟨l,r,wrong⟩ := picked i hi
  obtain ⟨low,high⟩ := range i (small (List.mem_filter.mp hi).1)
  exact ⟨Nat.lt_of_lt_of_le low l,Nat.lt_of_lt_of_le r high,wrong⟩

/-- K+1−N distinct prediction errors, uniformly for a given base, number
of states, output coding and large interval. -/
theorem count (g : Star u v) (hb : 1 < b) (M : DigitMachine b N F)
    (sep : f 1 ≠ f 2) (pos : 0 < K) (room : Large u v a (scale b K)) :
    ∃ errors : List Nat, errors.Nodup ∧ K+1 ≤ errors.length+N ∧
      ∀ m ∈ errors, a < m ∧ m < a+(scale b K)^2 ∧ Error u v a f F m := by
  let n := scale b K
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨k,wide,near⟩ := next_power hb (show 0 < 455*n by omega)
  have cap := budget pos (rfl : n=scale b K) near
  apply count_on g hb M sep room hn wide (Nat.le_refl _) cap
  intro d hd hk
  have h := Nat.mul_le_mul_left (30*b^k) hk
  exact short_factor (Nat.mul_pos (by omega) hd) (by omega)

end IMark.Long.OffsetGrid.WeightPair
