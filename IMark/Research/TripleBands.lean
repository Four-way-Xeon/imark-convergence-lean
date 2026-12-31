import IMark.Research.Transfer14FrontTriple
import IMark.Research.UniformMultiples

/-!
# A linear-density test for triples of losing multiples of five

A window law from outcome agreement and a local triple test give a
thin cover by dilations. Only six exponents of two occur, even if
the assumed bound is large. Distinct available scales have ratio at
least 9/8. This makes the visits from a short band of indices
disjoint without having to divide the count by the number of scales.
-/

namespace IMark.Long.Train.Bands

open Rank IMark.Ternary

variable {u v c i j k a b d e p q n m R : Nat} {P : Nat → Prop}

/-- The only multipliers used by the cover. -/
def Scale (p : Nat) : Prop :=
  ∃ a b, a ≤ 5 ∧ p = 2^a*3^b

theorem Scale.pos (h : Scale p) : 0 < p := by
  obtain ⟨a,b,_,rfl⟩ := h
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem power_separation (ha : a ≤ 5) (hb : b ≤ 5) (t : Nat) :
    2^a = 2^b*3^t ∨ 9*2^a ≤ 8*(2^b*3^t) ∨ 9*(2^b*3^t) ≤ 8*2^a := by
  by_cases ht : t ≤ 3
  · have tab : ∀ x y : Fin 6, ∀ z : Fin 4,
        2^x.val = 2^y.val*3^z.val ∨ 9*2^x.val ≤ 8*(2^y.val*3^z.val) ∨
        9*(2^y.val*3^z.val) ≤ 8*2^x.val := by decide +kernel
    exact tab ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨t,by omega⟩
  · have l : 3^4 ≤ 3^t := Nat.pow_le_pow_right (by decide) (by omega)
    have r : 2^a ≤ 2^5 := Nat.pow_le_pow_right (by decide) ha
    have s := Nat.le_mul_of_pos_left (3^t) (Nat.pow_pos (n := b) (by decide : 0 < 2))
    exact .inr (.inl (by omega))

private theorem ordered (ha : a ≤ 5) (hb : b ≤ 5) (h : i ≤ j) :
    2^a*3^i = 2^b*3^j ∨ 9*(2^a*3^i) ≤ 8*(2^b*3^j) ∨
      9*(2^b*3^j) ≤ 8*(2^a*3^i) := by
  rw [show 2^b*3^j = 2^b*3^(j-i)*3^i by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel h]]
  rcases power_separation ha hb (j-i) with h|h|h
  · exact .inl (congrArg (· * 3^i) h)
  · right; left
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (3^i) h
  · right; right
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (3^i) h

theorem Scale.separation (hp : Scale p) (hq : Scale q) (h : p < q) : 9*p ≤ 8*q := by
  obtain ⟨a,i,ha,rfl⟩ := hp
  obtain ⟨b,j,hb,rfl⟩ := hq
  rcases Nat.le_total i j with ij|ji
  · have := ordered ha hb ij
    omega
  · have := ordered hb ha ji
    omega

/-- A marked index on a short list of quotient rows. -/
def Near (P : Nat → Prop) (n : Nat) : Prop :=
  ∃ r m, r < 25 ∧ n/Train.scale r ≤ m+12 ∧ m ≤ n/Train.scale r+10 ∧ P m

/-- Each sufficiently late hit has a marked neighbour, or can
be inherited at the preceding ternary scale. -/
def Locates (u v : Nat) (P : Nat → Prop) : Prop :=
  ∀ n, 15552 ≤ n → value u v (5*n) = 0 →
    Near P n ∨ (n%3 ≠ 0 ∧ value u v (5*((n+2)/3)) = 0)

theorem triples (g : Star u v) : Locates u v (Triple u v) :=
  fun _ hn hp => cluster_or_third g hn hp

/-- Each occupied index either gives a mark or descends to the
preceding ternary scale. A right endpoint divisible by three stops
the descent by the time we reach the unscaled interval. -/
theorem Locates.in_cell (law : Locates u v P) (hj : 15552 ≤ j) (hd : j%3 = 0)
    (hl : (j-1)*3^k < n) (hr : n ≤ j*3^k) (hit : value u v (5*n) = 0) :
    ∃ h m, h ≤ k ∧ (j-1)*3^h < m ∧ m ≤ j*3^h ∧ Near P m := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at hl hr
    have eq : n = j := by omega
    subst n
    exact ⟨0,j,by decide,by simp;omega,by simp,
      (law j hj hit).resolve_right (fun h => h.1 hd)⟩
  | succ k ih =>
    have high := Nat.le_mul_of_pos_right (j-1) (Nat.pow_pos (n := k+1) (by decide : 0 < 3))
    rcases law n (by omega : 15552 ≤ n) hit with h|⟨_,h⟩
    · exact ⟨k+1,n,Nat.le_refl _,hl,hr,h⟩
    rw [Nat.pow_succ,← Nat.mul_assoc] at hl hr
    obtain ⟨w,t,hw,z⟩ := ih (n := (n+2)/3) (by omega) (by omega) h
    exact ⟨w,t,by omega,z⟩

theorem cluster_in_cell (g : Star u v) (hj : 15552 ≤ j) (hd : j%3 = 0)
    (hl : (j-1)*3^k < n) (hr : n ≤ j*3^k) (hit : value u v (5*n) = 0) :
    ∃ h m, h ≤ k ∧ (j-1)*3^h < m ∧ m ≤ j*3^h ∧ Cluster u v m :=
  (triples g).in_cell hj hd hl hr hit

private theorem complementary (hr : i < 25) (he : 1 ≤ e) (he' : e ≤ 3) :
    ∃ a b, a ≤ 5 ∧ b ≤ 5 ∧ (e*Train.scale i)*(2^a*3^b) = 7776 := by
  have tab : ∀ r : Fin 25, ∀ t : Fin 3,
      ((t.val+1)*Train.scale r.val)*
        (2^(5-r.val/5-t.val%2)*3^(5-r.val%5-t.val/2)) = 7776 := by decide +kernel
  exact ⟨5-i/5-(e-1)%2,5-i%5-(e-1)/2,by omega,
    by omega,by
      simpa only [Nat.sub_add_cancel he] using tab ⟨i,hr⟩ ⟨e-1,by omega⟩⟩

/-- Use the smallest power of three at least R. -/
private theorem pad (hr : 0 < R) : ∃ k, R ≤ 3^k ∧ 3^k ≤ 3*R := by
  suffices ∀ t, R ≤ 3^t → ∃ k, R ≤ 3^k ∧ 3^k ≤ 3*R from
    this R (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  intro t
  induction t with
  | zero => exact fun h => ⟨0,h,by simp;omega⟩
  | succ t ih =>
    intro h
    by_cases z : R ≤ 3^t
    · exact ih z
    exact ⟨t+1,h,by rw [Nat.pow_succ];omega⟩

/-- At index i the interval for scale p is open on the left and
closed on the right. This matters for adjacent i. -/
def Band (i p q : Nat) := 12*i*p < q+7*p ∧ q ≤ 12*i*p+5*p

private theorem rescale {h D : Nat} (hd : 0 < D) (big : D ≤ 3888)
    (eq : D*p = 7776*3^h)
    (lo : 93312*i*3^h < D*(q+13)+3*3^h)
    (hi : D*q ≤ 93312*i*3^h+10*D) :
    Band i p q := by
  have ID : D*(12*i*p) = 12*i*(D*p) := by ac_rfl
  rw [eq,show 12*i*(7776*3^h) = 93312*(i*3^h) by
    rw [← Nat.mul_assoc, Nat.mul_right_comm 12 i 7776, Nat.mul_assoc]] at ID
  rw [Nat.mul_assoc 93312] at lo hi
  have pos : 0 < 3^h := Nat.pow_pos (by decide)
  have h7 : D*(7*p) = 7*(D*p) := by ac_rfl
  have h5 : D*(5*p) = 5*(D*p) := by ac_rfl
  rw [eq] at h7 h5
  rw [Nat.mul_add,Nat.mul_comm D 13] at lo
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [Nat.mul_add]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_add]
    omega

/-- A visit to the chosen ternary cell forces a mark on some row. -/
private theorem visit (law : Locates u v P) (hj : 15552 ≤ j) (div : j%3 = 0)
    (he : 1 ≤ e) (he' : e ≤ 3) (id : e*j = 93312*i)
    (hl : (j-1)*3^k < n) (hr : n ≤ j*3^k) (hit : value u v (5*n) = 0) :
    ∃ p q, Scale p ∧ p ≤ 7776*3^k ∧ Band i p q ∧ P q := by
  obtain ⟨h,m,hk,l,r,t,q,ht,h₁,h₂,z⟩ := law.in_cell hj div hl hr hit
  let d := Train.scale t
  have hd : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have size : d ≤ 1296 := by
    have tab : ∀ x : Fin 25, Train.scale x.val ≤ 1296 := by decide +kernel
    exact tab ⟨t,ht⟩
  obtain ⟨a,b,ha,hb,ab⟩ := complementary ht he he'
  let p := 2^a*3^(b+h)
  have eq : (e*d)*p = 7776*3^h := by
    rw [← ab]
    unfold p d
    rw [Nat.pow_add]
    ac_rfl
  have dp := Nat.mul_pos he hd
  have sz : e*d ≤ 3888 := Nat.mul_le_mul he' size
  refine ⟨p,q,⟨a,b+h,ha,rfl⟩,?_,?_,z⟩
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ dp)
      (by rw [eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
  apply rescale dp sz eq
  · have hlt : m < (q+13)*d := (Nat.div_lt_iff_lt_mul hd).mp (by change m/d ≤ q+12 at h₁; omega)
    have ll : j*3^h < (q+13)*d+3^h := by
      rw [show j = (j-1)+1 by omega,Nat.succ_mul]
      omega
    have f := Nat.mul_lt_mul_of_pos_left ll he
    rw [← Nat.mul_assoc,id,Nat.mul_add,show e*((q+13)*d) = e*d*(q+13) by ac_rfl] at f
    have := Nat.mul_le_mul_right (3^h) he'
    omega
  · change q ≤ m/d+10 at h₂
    have a₁ := Nat.mul_le_mul_left d h₂
    rw [Nat.mul_add] at a₁
    have a₂ := Nat.mul_div_le m d
    have a₃ : d*q ≤ j*3^h+10*d := by rw [Nat.mul_comm 10]; omega
    have f := Nat.mul_le_mul_left e a₃
    rwa [← Nat.mul_assoc,Nat.mul_add,← Nat.mul_assoc,id,
      show e*(10*d) = 10*(e*d) by ac_rfl] at f

/-- A putative bound forces a mark at every index after allowing
only a fixed finite list of dilations. The list grows logarithmically
with the bound. -/
theorem Locates.cover (law : Locates u v P) (g : Star u v) (hc : PaperBound u v c) (hi : 0 < i) :
    ∃ p q, Scale p ∧ p ≤ 23328*((c-v)/5+1) ∧ Band i p q ∧ P q := by
  let R := (c-v)/5+1
  obtain ⟨k,hr,hr'⟩ := pad (Nat.zero_lt_succ ((c-v)/5))
  let x := 93312*i*3^k
  have rx : R ≤ x := Nat.le_trans hr (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide) hi))
  obtain ⟨n,e,_,he,he',l,r,hit⟩ := MultipleDensity.centre_window g hc (x-R)
  have tab : ∃ j, 15552 ≤ j ∧ j%3 = 0 ∧ e*j = 93312*i := by
    have cases : e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases cases with rfl|rfl|rfl
    · exact ⟨93312*i,by omega,by omega,by omega⟩
    · exact ⟨46656*i,by omega,by omega,by omega⟩
    · exact ⟨31104*i,by omega,by omega,by omega⟩
  obtain ⟨j,hj,div,id⟩ := tab
  have xj : x = e*(j*3^k) := by unfold x;rw [← id,Nat.mul_assoc]
  have low : (j-1)*3^k < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    have move : e*((j-1)*3^k)+e*3^k = x := by
      rw [← Nat.mul_add,← Nat.succ_mul,show (j-1).succ = j by omega,← xj]
    have := Nat.le_mul_of_pos_left (3^k) he
    omega
  have high : n ≤ j*3^k := Nat.le_of_mul_le_mul_left (by rw [← xj]; unfold R at *;omega) he
  obtain ⟨p,q,sp,up,z⟩ := visit law hj div he he' id low high hit
  exact ⟨p,q,sp,by omega,z⟩

private theorem inside (h : Band i p q) (a : 8*k < i) (b : i ≤ 9*k) :
    (96*k+5)*p < q ∧ q ≤ (108*k+5)*p := by
  have lo := Nat.mul_le_mul_right p (show 96*k+12 ≤ 12*i by omega)
  have hi := Nat.mul_le_mul_right p (show 12*i ≤ 108*k by omega)
  rw [Nat.add_mul] at lo
  unfold Band at h
  rw [Nat.add_mul, Nat.add_mul]
  omega

private theorem ordered_disjoint (l : (96*k+5)*q < n) (r : n ≤ (108*k+5)*p)
    (hp : Scale p) (hq : Scale q) : q ≤ p := by
  apply Nat.le_of_not_lt
  intro h
  have ratio := hp.separation hq h
  have m := Nat.mul_le_mul_left k ratio
  rw [Nat.mul_left_comm k 9,Nat.mul_left_comm k 8] at m
  rw [Nat.add_mul, Nat.mul_assoc 96] at l
  rw [Nat.add_mul, Nat.mul_assoc 108] at r
  omega

/-- The count never pays a multiplicity factor for the number of
different ternary stopping times. -/
theorem disjoint (hp : Scale p) (hq : Scale q)
    (hi : 8*k < i) (hi' : i ≤ 9*k) (hj : 8*k < j) (hj' : j ≤ 9*k) (ij : i < j)
    (a : Band i p n) (b : Band j q n) : False := by
  obtain ⟨l,r⟩ := inside a hi hi'
  obtain ⟨s,t⟩ := inside b hj hj'
  have eq := Nat.le_antisymm (ordered_disjoint l t hq hp) (ordered_disjoint s r hp hq)
  subst q
  have step := Nat.mul_le_mul_right p (show 12*i+12 ≤ 12*j by omega)
  rw [Nat.add_mul] at step
  unfold Band at a b
  omega

/-- The constant includes rounding at the last endpoint. -/
def width (v c : Nat) := 2660000*((c-v)/5+1)

private theorem endpoint (h : Band i p q) (l : 8*k < i) (r : i ≤ 9*k)
    (hp : p ≤ 23328*((c-v)/5+1)) :
    q < k*width v c := by
  have le := (inside h l r).2
  have step := Nat.mul_le_mul (show 108*k+5 ≤ 113*k by omega) hp
  have pos : 0 < k*((c-v)/5+1) := Nat.mul_pos (by omega) (by omega)
  rw [show 113*k*(23328*((c-v)/5+1)) = 2636064*(k*((c-v)/5+1)) by
    rw [← Nat.mul_assoc,Nat.mul_right_comm 113, Nat.mul_assoc]] at step
  rw [width,Nat.mul_left_comm k]
  omega

instance : DecidablePred (Triple u v) := fun n => by unfold Triple Double; infer_instance

/-- A lower bound for every prefix in the centre index (heap/5). -/
theorem Locates.count [DecidablePred P] (law : Locates u v P) (g : Star u v) (hc : PaperBound u v c) (N : Nat) :
    N/width v c ≤ tally P N := by
  let K := N/width v c
  have pick (i : Nat) : ∃ m, ∃ p, Scale p ∧ p ≤ 23328*((c-v)/5+1) ∧
      Band (8*K+i+1) p m ∧ P m := by
    obtain ⟨p,q,h⟩ := law.cover g hc (Nat.zero_lt_succ (8*K+i))
    exact ⟨q,p,h⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  let events := (List.range K).map f
  have nd : events.Nodup := by
    unfold events
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.getElem_map,List.getElem_range]
    simp only [List.length_map,List.length_range] at hi hj
    obtain ⟨p,hp,_,a,_⟩ := hf i
    obtain ⟨q,hq,_,b,_⟩ := hf j
    intro eq
    rw [eq] at a
    exact disjoint (k := K) hp hq (by omega) (by omega) (by omega) (by omega)
      (by omega) a b
  have sub : events ⊆ (List.range N).filter (fun x => decide (P x)) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    have := List.mem_range.mp hi
    obtain ⟨p,_,hp,b,z⟩ := hf i
    have lt := endpoint (k := K) b (by omega) (by omega) hp
    have le : K*width v c ≤ N := Nat.div_mul_le_self _ _
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le lt le), decide_eq_true z⟩
  have h := nd.length_le_of_subset sub
  simpa only [K,tally,events,List.length_map,List.length_range] using h

theorem Locates.density [DecidablePred P] (law : Locates u v P) (g : Star u v) (hc : PaperBound u v c) :
    LowerDensity P := by
  let W := width v c
  have hw : 0 < W := Nat.mul_pos (by decide) (Nat.zero_lt_succ _)
  refine ⟨2*W,W,by omega,?_⟩
  intro N hn
  have h : N/W ≤ tally P N := law.count g hc N
  have big := Nat.lt_mul_div_succ N hw
  have start := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hn : 1*W ≤ N)
  have l := Nat.mul_le_mul_left W (show N/W+1 ≤ 2*tally P N by omega)
  rw [Nat.mul_left_comm W 2] at l
  rw [Nat.mul_assoc]
  omega

theorem cover (g : Star u v) (hc : PaperBound u v c) (hi : 0 < i) :
    ∃ p q, Scale p ∧ p ≤ 23328*((c-v)/5+1) ∧ Band i p q ∧ Triple u v q :=
  (triples g).cover g hc hi

theorem count (g : Star u v) (hc : PaperBound u v c) (N : Nat) :
    N/width v c ≤ tally (Triple u v) N :=
  (triples g).count g hc N

theorem density (g : Star u v) (hc : PaperBound u v c) :
    LowerDensity (Triple u v) :=
  (triples g).density g hc

end IMark.Long.Train.Bands
