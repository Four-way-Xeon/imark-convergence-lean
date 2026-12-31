import IMark.Research.DyadicWeight
import IMark.Research.TernaryAutomatic
import IMark.Research.AutomaticPower

/-!
# A binary automatic outcome forces positive density at the centres

Base-power invariance gives a finite classification of binary
prefixes from any automaton in base 2^d.
On an interval with interior, this bounds the number of extra
binary digits needed to reach a hit.

Apply this first to the exceptional zeros, whose interior is
unconditional. The empty-tree theorem forces interior at the
multiples of five. Applying the same argument a second time
and counting disjoint prefixes gives positive lower density.
-/

namespace IMark.Dyadic

open Long Long.Complexity

variable {P : Nat → Prop} {f : Nat → Nat} {d x y j n k p u J : Nat}

def Prefix (x j y : Nat) := x*2^j ≤ y ∧ y < (x+1)*2^j

/-- Every prefix in a fixed binary cylinder has a hit after at most
J extra digits. The exact suffix length may depend on the prefix. -/
def Fills (P : Nat → Prop) (p J : Nat) :=
  ∀ k x, Prefix p k x → ∃ j, j ≤ J ∧ ∃ y, Prefix x j y ∧ P y

private def FiniteSuffixes (P : Nat → Prop) :=
  ∃ B : Nat, ∃ key : Nat → Nat, (∀ x, key x < B) ∧
    ∀ x y, 0 < x → 0 < y → key x = key y →
      ∀ j i, i < 2^j → (P (2^j*x+i) ↔ P (2^j*y+i))

private theorem finite_suffixes (aut : Automatic (2^d) f) (hd : 0 < d)
    (R : Nat → Prop) (law : ∀ n, P n ↔ f n = 0 ∧ R (n%5)) : FiniteSuffixes P := by
  obtain ⟨B,⟨M⟩⟩ := aut.of_power hd
  let key := fun x => (M.state x).val
  have small (x : Nat) : key x < B := (M.state x).isLt
  refine ⟨5*B,fun x => x%5+5*key x,fun x => pair_lt (Nat.mod_lt _ (by decide)) (small x),?_⟩
  intro x y hx hy e j i hi
  obtain ⟨rem,eq⟩ := pair_unique (Nat.mod_lt x (by decide : 0 < 5))
    (Nat.mod_lt y (by decide : 0 < 5)) e
  have hr : (2^j*x+i)%5 = (2^j*y+i)%5 := by
    rw [Nat.add_mod,Nat.mul_mod,rem,← Nat.mul_mod,← Nat.add_mod]
  rw [law,law,M.aligned_blocks (by decide) hx hy (Fin.ext eq) hi,hr]

private theorem bounded (F : Nat → Nat → Prop) (B : Nat) :
    ∃ J, ∀ q, q < B → (∃ j, F q j) → ∃ j, j ≤ J ∧ F q j := by
  induction B with
  | zero => exact ⟨0,fun _ h => by omega⟩
  | succ B ih =>
    obtain ⟨J,h⟩ := ih
    by_cases e : ∃ j, F B j
    · obtain ⟨s,hs⟩ := e
      refine ⟨J+s,?_⟩
      intro q hq ex
      by_cases eq : q = B
      · subst q; exact ⟨s,by omega,hs⟩
      obtain ⟨j,hj,f⟩ := h q (by omega) ex
      exact ⟨j,by omega,f⟩
    · refine ⟨J,?_⟩
      intro q hq ex
      have ne : q ≠ B := fun eq => e (eq ▸ ex)
      exact h q (by omega) ex

private theorem Interior.fill (full : Interior P) (states : FiniteSuffixes P) :
    ∃ p J, 0 < p ∧ Fills P p J := by
  obtain ⟨a,b,ha,hab,hit⟩ := full
  obtain ⟨B,key,small,same⟩ := states
  let F := fun q j => ∃ y i, 0 < y ∧ key y = q ∧ i < 2^j ∧ P (2^j*y+i)
  obtain ⟨J,cap⟩ := bounded F B
  refine ⟨a,J,ha,?_⟩
  intro k x px
  have hx := Nat.lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos (by decide))) px.1
  have low : a*2^(k+2) < x*4+1 := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    have := px.1
    omega
  have high : x*4+2 < b*2^(k+2) := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    have := Nat.lt_of_lt_of_le px.2 (Nat.mul_le_mul_right _ hab)
    omega
  obtain ⟨t,_,m,hl,hh,good⟩ := hit (k+2) (x*4+1) (x*4+2) low (by omega) high 0
  have ex : ∃ j, F (key x) j := by
    have pos : 0 < 2^t := Nat.pow_pos (by decide)
    rw [Nat.succ_mul,Nat.mul_assoc] at hl
    rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_assoc] at hh
    have bot : 2^(2+t)*x ≤ m := by
      rw [Nat.mul_comm,Nat.pow_add,show (2:Nat)^2 = 4 by rfl]
      omega
    have top : m < 2^(2+t)*x+2^(2+t) := by
      rw [Nat.mul_comm _ x,Nat.pow_add,show (2:Nat)^2 = 4 by rfl]
      omega
    refine ⟨2+t,x,m-2^(2+t)*x,hx,rfl,by omega,?_⟩
    rwa [Nat.add_sub_of_le bot]
  obtain ⟨j,hj,y,i,hy,e,hi,hp⟩ := cap (key x) (small x) ex
  refine ⟨j,hj,2^j*x+i,?_,(same y x hy hx e j i hi).mp hp⟩
  unfold Prefix
  rw [Nat.succ_mul,Nat.mul_comm x]
  omega

theorem Interior.fill_of_automatic (full : Interior P) (aut : Automatic (2^d) f)
    (hd : 0 < d) (R : Nat → Prop) (law : ∀ n, P n ↔ f n = 0 ∧ R (n%5)) :
    ∃ p J, 0 < p ∧ Fills P p J :=
  full.fill (finite_suffixes aut hd R law)

/-- If every prefix in one interval has a bounded extension to an
exceptional zero, the losing centres must themselves have interior. -/
theorem Fills.center_interior (f : Fills (Extra u) p J) (hu : u = 1 ∨ u = 2) (hp : 0 < p) :
    Interior (Center u) := by
  apply interior_iff.mpr
  intro nd
  obtain ⟨N,h⟩ := nd.dry hu hp (Nat.lt_succ_self p) J
  obtain ⟨x,lo,hi,dry⟩ := h N (Nat.le_refl _)
  obtain ⟨j,hj,y,py,hit⟩ := f N x ⟨lo,hi⟩
  exact dry j hj y py.1 py.2 hit

/-- This implication works for any automatic stream whose zeros
encode the losing heaps, including the full game values. -/
theorem automatic_center_interior (hu : u = 1 ∨ u = 2)
    (aut : Automatic (2^d) f) (hd : 0 < d)
    (same : ∀ n, value u (5-u) n = 0 ↔ f n = 0) : Interior (Center u) := by
  obtain ⟨p,J,hp,fill⟩ := (extra_interior hu).fill_of_automatic aut hd
    (fun r => r ≠ u ∧ r ≠ 5-u) (fun n => by unfold Extra; rw [same])
  exact fill.center_interior hu hp

/-- Distinct prefixes in the same cylinder stay disjoint even when
the two suffixes have different lengths. -/
private theorem Prefix.unique {s r : Nat} (hp : 0 < p) (px : Prefix p k x)
    (py : Prefix p k y) (tx : Prefix x s n) (ty : Prefix y r n) : x = y := by
  have separate {a b i j : Nat} (pa : Prefix p k a) (pb : Prefix p k b)
      (ta : Prefix a i n) (tb : Prefix b j n) (lt : i < j) : False := by
    have e := Nat.le_mul_of_pos_left (2^k) hp
    have hi := pa.2
    have lo := pb.1
    rw [Nat.succ_mul] at hi
    have h₁ := Nat.mul_le_mul_right (2^i) (show a+1 ≤ b*2 by omega)
    have h₂ := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
    rw [Nat.pow_succ,Nat.mul_comm (2^i),← Nat.mul_assoc] at h₂
    have := ta.2
    have := tb.1
    omega
  have eq : s = r := by
    have := Nat.le_of_not_gt (separate px py tx ty)
    have := Nat.le_of_not_gt (separate py px ty tx)
    omega
  subst r
  have pos := Nat.pow_pos (n := s) (by decide : 0 < 2)
  have h₂ : x < y+1 := (Nat.mul_lt_mul_right pos).mp (Nat.lt_of_le_of_lt tx.1 ty.2)
  have h₃ : y < x+1 := (Nat.mul_lt_mul_right pos).mp (Nat.lt_of_le_of_lt ty.1 tx.2)
  omega

private theorem Fills.count (fill : Fills (Center u) p J) (hp : 0 < p)
    (k N : Nat) (high : (p+1)*2^J*2^k ≤ N) :
    2^k ≤ Ternary.tally (fun m => value u (5-u) (5*m) = 0) N := by
  let x := fun i => p*2^k+i
  have px (i : Nat) (hi : i < 2^k) : Prefix p k (x i) := by
    unfold Prefix x
    rw [Nat.succ_mul]
    omega
  have ex (i : Nat) : ∃ m, i < 2^k → value u (5-u) (5*m) = 0 ∧
      ∃ j, j ≤ J ∧ Prefix (x i) j (5*m) := by
    by_cases hi : i < 2^k
    · obtain ⟨j,hj,_,py,⟨m,rfl⟩,good⟩ := fill k (x i) (px i hi)
      exact ⟨m,fun _ => ⟨good,j,hj,py⟩⟩
    · exact ⟨0,fun e => False.elim (hi e)⟩
  obtain ⟨choose,pick⟩ := Classical.skolem.mp ex
  let hits := (List.range (2^k)).map choose
  have nd : hits.Nodup := by
    unfold hits
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    intro eq
    obtain ⟨_,s,_,ps⟩ := pick i hi
    obtain ⟨_,r,_,pr⟩ := pick j hj
    rw [eq] at ps
    have := Prefix.unique hp (px i hi) (px j hj) ps pr
    unfold x at this
    omega
  have sub : hits ⊆ (List.range N).filter (fun m => decide (value u (5-u) (5*m) = 0)) := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have il := List.mem_range.mp hi
    obtain ⟨good,j,hj,pm⟩ := pick i il
    have lt := pm.2
    have le := Nat.mul_le_mul (show x i+1 ≤ (p+1)*2^k from (px i il).2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    rw [Nat.mul_right_comm (p+1)] at le
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true good⟩
  have := nd.length_le_of_subset sub
  simpa only [Ternary.tally,hits,List.length_map,List.length_range] using this

theorem Fills.centers_density (fill : Fills (Center u) p J) (hp : 0 < p) :
    Ternary.LowerDensity (fun m => value u (5-u) (5*m) = 0) := by
  let A := (p+1)*2^J
  have ha : 0 < A := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  refine ⟨2*A,A,by omega,?_⟩
  intro N hn
  obtain ⟨k,_,lo,hi⟩ := bracket ha (N := 0) (m := N) (by simpa using hn)
  have bound := Nat.mul_le_mul_left (2*A) (fill.count hp k N lo)
  rw [Nat.pow_succ,show A*(2^k*2) = 2*A*2^k by ac_rfl] at hi
  exact Nat.le_trans (Nat.le_of_lt hi) bound

/-- Either starred game: any automatic stream in a power-of-two
base with the right zero set forces a positive lower density of
losing heaps among the multiples of five. -/
theorem automatic_density (hu : u = 1 ∨ u = 2)
    (aut : Automatic (2^d) f) (hd : 0 < d)
    (same : ∀ n, value u (5-u) n = 0 ↔ f n = 0) :
    Ternary.LowerDensity (fun m => value u (5-u) (5*m) = 0) := by
  have full := automatic_center_interior hu aut hd same
  obtain ⟨p,J,hp,fill⟩ := full.fill_of_automatic aut hd (fun r => r = 0)
    (fun n => by unfold Center; rw [same,Nat.dvd_iff_mod_eq_zero,and_comm])
  exact fill.centers_density hp

theorem centers_density (hu : u = 1 ∨ u = 2)
    (aut : Automatic (2^d) (RayAutomatic.labels u (5-u))) (hd : 0 < d) :
    Ternary.LowerDensity (fun m => value u (5-u) (5*m) = 0) :=
  automatic_density hu aut hd (fun n => (RayAutomatic.labels_zero _ _ n).symm)

end IMark.Dyadic
