import IMark.Research.GrowthScale
import IMark.Research.TernaryAutomatic

/-!
# A finite automaton with interior has positive lower density

A prefix with arbitrarily late hits in every subinterval has at
least one accepting continuation from every descendant. Finitely
many automaton states give a uniform bound on the shortest such
continuation. Suffix lengths may vary across the chosen prefixes.
The prefixes are in one cylinder, so their continuations are disjoint.
-/

namespace IMark.GrowthScale

open Long.Complexity
open Ternary (tally LowerDensity)

variable {P : Nat → Prop} {f : Nat → Nat} {b k n p x y J : Nat}

private def Prefix (b x j y : Nat) := x*b^j ≤ y ∧ y < (x+1)*b^j

/-- Interior supplies a cylinder on which every deeper prefix extends. -/
private theorem populated (hb : 1 < b) (full : ¬ ND b P) :
    ∃ p : Nat, 0 < p ∧ ∀ k x, Prefix b p k x → ∃ j z, Prefix b x j z ∧ P z := by
  apply Classical.byContradiction
  intro no
  apply full
  intro a c ha ac
  by_cases all : ∀ k x, Prefix b a k x → ∃ j z, Prefix b x j z ∧ P z
  · exact False.elim (no ⟨a,ha,all⟩)
  obtain ⟨k,bad⟩ := Classical.not_forall.mp all
  obtain ⟨x,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨px,miss⟩ := Classical.not_imp.mp bad
  have size : 3 < b^3 := Nat.lt_pow_self hb
  have lower := Nat.mul_le_mul_right (b^3) px.1
  have upper := Nat.mul_le_mul_right (b^3)
    (Nat.lt_of_lt_of_le px.2 (Nat.mul_le_mul_right _ ac))
  rw [Nat.succ_mul] at upper
  refine ⟨k+3,x*b^3+1,x*b^3+2,?_,by omega,?_,0,?_⟩
  · rw [Nat.pow_add,← Nat.mul_assoc]; omega
  · rw [Nat.pow_add,← Nat.mul_assoc]; omega
  · intro j _ z lo hi hit
    apply miss
    refine ⟨3+j,z,?_,hit⟩
    unfold Prefix
    rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    rw [Nat.succ_mul] at lo
    exact ⟨by omega,Nat.lt_of_le_of_lt hi
      (Nat.mul_lt_mul_of_pos_right (by rw [Nat.succ_mul]; omega) (Nat.pow_pos (by omega)))⟩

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

private def Fills (b : Nat) (P : Nat → Prop) (p J : Nat) :=
  ∀ k x, Prefix b p k x → ∃ j, j ≤ J ∧ ∃ y, Prefix b x j y ∧ P y

private theorem fills (hb : 1 < b) (full : ¬ ND b P) (aut : Automatic b f)
    (R : Nat → Prop) (law : ∀ n, P n ↔ f n = 0 ∧ R (n%5)) :
    ∃ p J, 0 < p ∧ Fills b P p J := by
  obtain ⟨N,⟨M⟩⟩ := aut
  let key := fun x => x%5+5*(M.state x).val
  have small (x) : key x < 5*N := pair_lt (Nat.mod_lt _ (by decide)) (M.state _).isLt
  have same {x y j i : Nat} (hx : 0 < x) (hy : 0 < y) (e : key x = key y)
      (hi : i < b^j) : P (b^j*x+i) ↔ P (b^j*y+i) := by
    obtain ⟨rem,eq⟩ := pair_unique (Nat.mod_lt x (by decide : 0 < 5))
      (Nat.mod_lt y (by decide : 0 < 5)) e
    have hr : (b^j*x+i)%5 = (b^j*y+i)%5 := by
      rw [Nat.add_mod,Nat.mul_mod,rem,← Nat.mul_mod,← Nat.add_mod]
    rw [law,law,M.aligned_blocks hb hx hy (Fin.ext eq) hi,hr]
  obtain ⟨p,hp,hit⟩ := populated hb full
  let F := fun q j => ∃ y i, 0 < y ∧ key y = q ∧ i < b^j ∧ P (b^j*y+i)
  obtain ⟨J,cap⟩ := bounded F (5*N)
  refine ⟨p,J,hp,?_⟩
  intro k x px
  have hx := Nat.lt_of_lt_of_le (Nat.mul_pos hp (Nat.pow_pos (by omega))) px.1
  obtain ⟨t,z,⟨lo,hi⟩,good⟩ := hit k x px
  rw [Nat.succ_mul] at hi
  have ex : ∃ j, F (key x) j := by
    refine ⟨t,x,z-x*b^t,hx,rfl,by omega,?_⟩
    rwa [Nat.mul_comm (b^t),Nat.add_sub_of_le lo]
  obtain ⟨j,hj,y,i,hy,e,hi,hp⟩ := cap (key x) (small x) ex
  refine ⟨j,hj,b^j*x+i,?_,(same hy hx e hi).mp hp⟩
  unfold Prefix
  rw [Nat.succ_mul,Nat.mul_comm x]
  omega

private theorem Prefix.unique {s r : Nat} (hb : 1 < b) (hp : 0 < p)
    (px : Prefix b p k x) (py : Prefix b p k y)
    (tx : Prefix b x s n) (ty : Prefix b y r n) : x = y := by
  have separate {a c i j : Nat} (pa : Prefix b p k a) (pc : Prefix b p k c)
      (ta : Prefix b a i n) (tc : Prefix b c j n) (lt : i < j) : False := by
    have e := Nat.le_mul_of_pos_left (b^k) hp
    have hi := pa.2
    have lo := pc.1
    rw [Nat.succ_mul] at hi
    have h₀ := Nat.mul_le_mul_left c (show 2 ≤ b by omega)
    have h₁ := Nat.mul_le_mul_right (b^i) (show a+1 ≤ c*b by omega)
    have h₂ := Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega : 0 < b) lt)
    rw [Nat.pow_succ,Nat.mul_comm (b^i),← Nat.mul_assoc] at h₂
    have := ta.2
    have := tc.1
    omega
  have eq : s = r := by
    have := Nat.le_of_not_gt (separate px py tx ty)
    have := Nat.le_of_not_gt (separate py px ty tx)
    omega
  subst r
  have pos := Nat.pow_pos (n := s) (by omega : 0 < b)
  have h₂ : x < y+1 := (Nat.mul_lt_mul_right pos).mp (Nat.lt_of_le_of_lt tx.1 ty.2)
  have h₃ : y < x+1 := (Nat.mul_lt_mul_right pos).mp (Nat.lt_of_le_of_lt ty.1 tx.2)
  omega

variable [DecidablePred P]

private theorem Fills.count (fill : Fills b P p J) (hb : 1 < b) (hp : 0 < p)
    (k N : Nat) (high : (p+1)*b^J*b^k ≤ N) : b^k ≤ tally P N := by
  let x := fun i => p*b^k+i
  have px (i : Nat) (hi : i < b^k) : Prefix b p k (x i) := by
    unfold Prefix x
    rw [Nat.succ_mul]
    omega
  have ex (i : Nat) : ∃ m, i < b^k → P m ∧ ∃ j, j ≤ J ∧ Prefix b (x i) j m := by
    by_cases hi : i < b^k
    · obtain ⟨j,hj,m,py,good⟩ := fill k (x i) (px i hi)
      exact ⟨m,fun _ => ⟨good,j,hj,py⟩⟩
    · exact ⟨0,fun e => False.elim (hi e)⟩
  obtain ⟨choose,pick⟩ := Classical.skolem.mp ex
  let hits := (List.range (b^k)).map choose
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
    have := Prefix.unique hb hp (px i hi) (px j hj) ps pr
    unfold x at this
    omega
  have sub : hits ⊆ (List.range N).filter (fun m => decide (P m)) := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have il := List.mem_range.mp hi
    obtain ⟨good,j,hj,pm⟩ := pick i il
    have lt := pm.2
    have le := Nat.mul_le_mul (show x i+1 ≤ (p+1)*b^k from (px i il).2)
      (Nat.pow_le_pow_right (by omega : 0 < b) hj)
    rw [Nat.mul_right_comm (p+1)] at le
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true good⟩
  have := nd.length_le_of_subset sub
  simpa only [tally,hits,List.length_map,List.length_range] using this

/-- For an automatic set, a nonempty interior of normalized limit
positions forces positive lower density of the marked integers. -/
theorem density_of_automatic (hb : 1 < b) (full : ¬ ND b P) (aut : Automatic b f)
    (R : Nat → Prop) (law : ∀ n, P n ↔ f n = 0 ∧ R (n%5)) : LowerDensity P := by
  obtain ⟨p,J,hp,fill⟩ := fills hb full aut R law
  let A := (p+1)*b^J
  have ha : 0 < A := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have grow (k : Nat) : A*b^k < A*b^(k+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb (by omega)) ha
  have bracket (N : Nat) (hn : A ≤ N) : ∃ k, A*b^k ≤ N ∧ N < A*b^(k+1) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction u with
    | zero => exact ⟨0,by simp,by simpa using grow 0⟩
    | succ u ih =>
      obtain ⟨k,h₁,h₂⟩ := ih
      by_cases e : A+u+1 < A*b^(k+1)
      · exact ⟨k,by omega,e⟩
      · have := grow (k+1)
        exact ⟨k+1,by omega,by omega⟩
  refine ⟨b*A,A,Nat.mul_pos (by omega) ha,?_⟩
  intro N hn
  obtain ⟨k,lo,hi⟩ := bracket N hn
  have bound := Nat.mul_le_mul_left (b*A) (fill.count hb hp k N lo)
  rw [Nat.pow_succ,show A*(b^k*b) = b*A*b^k by ac_rfl] at hi
  exact Nat.le_trans (Nat.le_of_lt hi) bound

end IMark.GrowthScale
