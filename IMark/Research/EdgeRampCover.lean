import IMark.Research.EdgeRampCount
import IMark.Research.SparseAlignedBox

/-!
# A quantitative progression test for bounded projection weights

Marked means that some exact quotient by a product of twos and
threes is a genuine losing heap. Check only starts x in one fixed
residue class modulo T, and test x, x+5T, …, x+5T(G−1).

For T coprime to 30 every choice of the class works. For T coprime
to five the zero class always works. A common gap bound G gives a
global weight ceiling of order TG·log(TG). Conversely, a weight
ceiling M gives a gap bound at most 2(M+1)², independent of T.
-/

namespace IMark.Long.EdgeRamp

open OffsetGrid Multiples

variable {u v G T r k M H n : Nat}

def Frequent (u v G : Nat) := ∀ x, ∃ i, i < G ∧ Marked u v (point x i)

def On (u v T r G : Nat) :=
  ∀ x, x%T = r%T → ∃ i, i < G ∧ Marked u v (x+5*T*i)

private theorem different {d m x i j : Nat} (cp : Nat.Coprime d m)
    (lt : i < j) (small : j < m) :
    (x+d*i)%m ≠ (x+d*j)%m := by
  intro eq
  obtain ⟨a,b,shift⟩ := Nat.mod_eq_mod_iff.mp eq
  have dv : m ∣ d*(j-i) := by
    rw [Nat.mul_sub,show d*j-d*i=a*m-b*m by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  have := Nat.le_of_dvd (by omega : 0 < j-i) (cp.symm.dvd_of_dvd_mul_left dv)
  omega

/-- Every block of m consecutive steps of coprime stride hits
each specified residue modulo m. -/
private theorem locate {d m : Nat} (cp : Nat.Coprime d m) (pos : 0 < m) (x y : Nat) :
    ∃ i, i < m ∧ (x+d*i)%m = y%m := by
  let f := fun i => (x+d*i)%m
  have nd : ((List.range m).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact different cp ij hj
  apply Classical.byContradiction
  intro no
  have miss : y%m ∉ (List.range m).map f := by
    intro mem
    obtain ⟨i,lo,e⟩ := List.mem_map.mp mem
    exact no ⟨i,List.mem_range.mp lo,e⟩
  have yes : (y%m :: (List.range m).map f).Nodup := List.nodup_cons.mpr ⟨miss,nd⟩
  have sub : (y%m :: (List.range m).map f) ⊆ List.range m := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|inmap
    · exact List.mem_range.mpr (Nat.mod_lt _ pos)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inmap
    exact List.mem_range.mpr (Nat.mod_lt _ pos)
  have impossible := yes.length_le_of_subset sub
  simp at impossible
  omega

/-- A bound on gaps within a single chosen residue class gives
a bound on gaps among the ordinary steps of five. -/
theorem On.frequent (h : On u v T r G) (pos : 0 < T) (cp : Nat.Coprime 5 T) :
    Frequent u v (T*G) := by
  intro x
  obtain ⟨j,lt,eq⟩ := locate cp pos (x+5) r
  obtain ⟨i,hi,hit⟩ := h _ eq
  have gap := Nat.mul_le_mul_left T (show i+1 ≤ G by omega)
  rw [Nat.mul_succ] at gap
  refine ⟨j+T*i,by omega,?_⟩
  unfold point
  rw [Nat.mul_assoc 5 T i] at hit
  rwa [show x+5*(j+T*i+1)=x+5+5*j+5*(T*i) by omega]

/-- At the basic step, a weight bound itself provides a linear
gap bound. -/
theorem frequent_of_bound (g : Rank.Star u v) (bound : ∀ x, weight u v x ≤ M) :
    Frequent u v (M+1) := by
  intro x
  apply Classical.byContradiction
  intro miss
  have dry : ∀ i, i < M+1 → ¬ Marked u v (point x i) :=
    fun i lo hit => miss ⟨i,lo,hit⟩
  have tall := stretch_of_clear g dry (M+1) (Nat.le_refl _)
  have := bound (x+5*(M+1))
  omega

/-- A high endpoint would supply a completely unmarked block. -/
theorem Frequent.bound (h : Frequent u v G) (g : Rank.Star u v)
    (positive : 0 < k) (scale : G*(k+2) ≤ 3^k) (n : Nat) :
    weight u v n < 2*(G*(k+2)) := by
  let H := G*(k+2)
  obtain ⟨i,lt,_⟩ := h 0
  have big : 3 ≤ H := Nat.le_trans (by omega : 3 ≤ k+2)
    (Nat.le_mul_of_pos_left _ (by omega : 0 < G))
  apply Nat.lt_of_not_ge
  intro tall
  have lo := size g n
  have eq : n-5*H+5*H=n := by change 2*H ≤ weight u v n at tall;omega
  have hi : H+H*3^0 ≤ weight u v (n-5*H+5*H) := by
    rw [eq,Nat.pow_zero,Nat.mul_one,← Nat.two_mul];exact tall
  have budget : H ≤ 3^((0+1)*k) := by simpa [H] using scale
  obtain ⟨s,_,empty,_⟩ := segment g hi budget (Nat.le_refl (G*(k+2)))
  obtain ⟨a,small,hit⟩ := h (n-5*H+5*s)
  exact empty a small hit

theorem On.bound (h : On u v T r G) (g : Rank.Star u v) (pos : 0<T)
    (cp : Nat.Coprime 5 T) (positive : 0<k) (scale : T*G*(k+2) ≤ 3^k) (n : Nat) :
    weight u v n < 2*(T*G*(k+2)) :=
  (h.frequent pos cp).bound g positive scale n

/-- A convenient explicit choice of k in terms of any upper
bound 3^j for T·G. -/
theorem On.log_bound {j : Nat} (h : On u v T r G) (g : Rank.Star u v) (pos : 0<T)
    (cp : Nat.Coprime 5 T) (scale : T*G ≤ 3^j) (n : Nat) :
    weight u v n < 2*(T*G*((j+(j+2))+2)) := by
  have low : j+1 ≤ 3^j := Nat.lt_pow_self (by decide)
  have up : j+(j+2)+2 ≤ 3^(j+2) := by rw [Nat.pow_add];omega
  apply h.bound g pos cp (by omega)
  rw [Nat.pow_add 3 j (j+2)]
  exact Nat.mul_le_mul scale up

private theorem covering {a b : Nat} (bound : ∀ x, weight u v x ≤ M)
    (ha : M+2 ≤ 2^(a+1)) (hb : 2*M+3 ≤ 3^(b+1)) (dv : 2^a*3^b ∣ n) :
    Marked u v n := by
  obtain ⟨i,j,y,_,_,eq,z⟩ := (IMark.Long.Aligned.box_iff dv ha hb).mp (bound n)
  exact ⟨i,j,y,eq,z⟩

/-- Either the stride is coprime to six, or every sampled
point is already a multiple of T. -/
theorem on_of_bound (bound : ∀ x, weight u v x ≤ M)
    (order : Nat.Coprime T 6 ∨ r%T=0) :
    On u v T r (2*((M+1)*(M+1))) := by
  obtain ⟨a,b,aa,bb,_,cap⟩ := IMark.Long.Aligned.balanced (Nat.succ_pos M)
  have ha : M+2 ≤ 2^(a+1) := by omega
  have hb : 2*M+3 ≤ 3^(b+1) := by omega
  let D := 2^a*3^b
  have pos : 0<D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have five : Nat.Coprime 5 D := ((by decide : Nat.Coprime 5 2).pow_right a).mul_right
    ((by decide : Nat.Coprime 5 3).pow_right b)
  intro x rem
  rcases order with unit|zero
  · have two : Nat.Coprime T 2 := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) unit
    have three : Nat.Coprime T 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) unit
    have cp : Nat.Coprime (5*T) D := five.mul_left
      ((two.pow_right a).mul_right (three.pow_right b))
    obtain ⟨i,lt,eq⟩ := locate cp pos x 0
    exact ⟨i,Nat.lt_of_lt_of_le lt cap,covering bound ha hb
      (Nat.dvd_of_mod_eq_zero (by rwa [Nat.zero_mod] at eq))⟩
  have dv : T ∣ x := Nat.dvd_of_mod_eq_zero (rem.trans zero)
  obtain ⟨i,lt,eq⟩ := locate five pos (x/T) 0
  have d : D ∣ x/T+5*i := Nat.dvd_of_mod_eq_zero (by rwa [Nat.zero_mod] at eq)
  have atX := Nat.dvd_mul_left_of_dvd d T
  rw [Nat.mul_add,Nat.mul_div_cancel' dv,← Nat.mul_assoc,Nat.mul_comm T 5] at atX
  exact ⟨i,Nat.lt_of_lt_of_le lt cap,covering bound ha hb atX⟩

theorem bounded_iff_on (g : Rank.Star u v) (pos : 0<T) (cp : Nat.Coprime 5 T)
    (order : Nat.Coprime T 6 ∨ r%T=0) :
    (∃ M, ∀ x, weight u v x ≤ M) ↔ ∃ G, On u v T r G := by
  constructor
  · rintro ⟨M,h⟩
    exact ⟨_,on_of_bound h order⟩
  rintro ⟨G,h⟩
  have lo := h.log_bound g pos cp (Nat.le_of_lt (Nat.lt_pow_self (n := T*G)
    (by decide : 1 < 3)))
  exact ⟨_,fun n => Nat.le_of_lt (lo n)⟩

/-- Restrict the centres of a rectangular multiplier test to a
single arithmetic progression, with no condition on the residue. -/
def ClassCover (u v T r a b : Nat) : Prop :=
  ∀ x, x%T=r%T → ∃ i j, i ≤ a ∧ j ≤ b ∧ value u v (x*(2^i*3^j))=0

variable {a b : Nat}

theorem class_of_bound (bound : ∀ x, weight u v x ≤ M) (T r : Nat) :
    ∃ a b, 2^a*3^b ≤ 2*((M+1)*(M+1)) ∧ ClassCover u v T r a b := by
  obtain ⟨a,b,aa,bb,_,cap⟩ := IMark.Long.Aligned.balanced (Nat.succ_pos M)
  exact ⟨a,b,cap,fun x _ => IMark.Long.Aligned.box_multiple (a := a) (b := b)
    (by omega) (by omega) (bound (2^a*3^b*x))⟩

private theorem split_class {D y : Nat} (pd : 0 < D)
    (eq : y%(D*T)=D*r%(D*T)) : ∃ x, y=D*x ∧ x%T=r%T := by
  obtain ⟨p,q,rel⟩ := Nat.mod_eq_mod_iff.mp eq
  rw [Nat.mul_left_comm p D T,Nat.mul_left_comm q D T,← Nat.mul_add] at rel
  have dy : D ∣ y := (Nat.dvd_add_left (Nat.dvd_mul_right D (p*T))).mp
    (by rw [rel];exact Nat.dvd_mul_right _ _)
  obtain ⟨x,rfl⟩ := dy
  rw [← Nat.mul_add] at rel
  exact ⟨x,rfl,Nat.mod_eq_mod_iff.mpr ⟨p,q,Nat.eq_of_mul_eq_mul_left pd rel⟩⟩

private theorem twice_price (u v m : Nat) :
    weight u v (2*m)+1 ≤ 2*(weight u v m+1) := by
  by_cases high : 0 < weight u v (2*m)
  · rw [weight_eq (weight_pos.mp high),half_exact (Nat.dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    omega
  omega

private theorem triple_price (u v m : Nat) :
    weight u v (3*m)+1 ≤ 3*(weight u v m+1) := by
  by_cases high : 0 < weight u v (3*m)
  · rw [weight_eq (weight_pos.mp high),third_exact (Nat.dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    omega
  omega

theorem smooth_price (u v a b m : Nat) :
    weight u v (2^a*3^b*m)+1 ≤ 2^a*3^b*(weight u v m+1) := by
  induction a with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.le_trans (triple_price _ _ _) (Nat.mul_le_mul_left _ ih)
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 2 (2^a) (3^b),Nat.mul_assoc 2 (2^a*3^b) m,
      Nat.mul_assoc 2 (2^a*3^b)]
    exact Nat.le_trans (twice_price _ _ _) (Nat.mul_le_mul_left _ ih)

private theorem inherit_price {x R i j : Nat}
    (high : 2^a*3^b*R < weight u v (2^a*3^b*x)+1) (lo : i ≤ a) (le : j ≤ b) :
    2^i*3^j*R ≤ weight u v (x*(2^i*3^j)) := by
  let d := 2^(a-i)*3^(b-j)
  have prod : d*(2^i*3^j)=2^a*3^b := by
    unfold d
    rw [show 2^(a-i)*3^(b-j)*(2^i*3^j)=2^(a-i)*2^i*(3^(b-j)*3^j) by ac_rfl,
      ← Nat.pow_add,← Nat.pow_add,Nat.sub_add_cancel lo,Nat.sub_add_cancel le]
  have up := smooth_price u v (a-i) (b-j) (x*(2^i*3^j))
  rw [show 2^(a-i)*3^(b-j)*(x*(2^i*3^j))=2^a*3^b*x by
    rw [Nat.mul_comm x,← Nat.mul_assoc];exact congrArg (·*x) prod] at up
  have scaled : d*(2^i*3^j*R) < d*(weight u v (x*(2^i*3^j))+1) := by
    rw [← Nat.mul_assoc,prod]
    exact Nat.lt_of_lt_of_le high up
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left scaled)

/-- A box of large weights, on L+1 bases in one prescribed class.
Record the exact location of the final top cell. -/
theorem slab {D L R : Nat} (g : Rank.Star u v) (pos : 0<T) (cp : Nat.Coprime 5 T)
    (d : D=2^a*3^b) (high : D*T*(L+1) + max 3 (D*R) < weight u v n+2) (r : Nat) :
    ∃ x s, x%T=r%T ∧ s<D*T ∧ D*(x+5*T*L)+5*s=n ∧
      ∀ l, l ≤ L → ∀ i j, i ≤ a → j ≤ b →
        2^i*3^j*R ≤ weight u v ((x+5*T*l)*(2^i*3^j)) := by
  have pd : 0<D := by rw [d];exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have co : Nat.Coprime 5 D := by
    rw [d]
    exact ((by decide : Nat.Coprime 5 2).pow_right a).mul_right ((by decide : Nat.Coprime 5 3).pow_right b)
  let h := D*T*(L+1)-1
  have room : 5*h ≤ n := by have := size g n;unfold h;omega
  let z := n-5*h
  have endeq : z+5*h=n := by unfold z;omega
  obtain ⟨j,lt,eq⟩ := locate (co.mul_right cp) (Nat.mul_pos pd pos) z (D*r)
  obtain ⟨x,orig,rem⟩ := split_class pd eq
  have atLevel (l : Nat) : D*(x+5*T*l)=z+5*(j+D*T*l) := by
    rw [Nat.mul_add D,← orig,Nat.mul_add 5,Nat.add_assoc]
    congr 1
    ac_rfl
  have spanEq : h+1=D*T*L+D*T := by unfold h;rw [Nat.mul_succ];omega
  refine ⟨x,h-(j+D*T*L),rem,by omega,?_,?_⟩
  · rw [atLevel]
    omega
  intro l le i j' li lj
  have smaller := Nat.mul_le_mul_left (D*T) le
  have prior := price_before g (x := z) (show j+D*T*l ≤ h by omega)
  rw [endeq,← atLevel l] at prior
  apply inherit_price (a := a) (b := b) _ li lj
  rw [← d]
  rw [Nat.mul_succ,← spanEq] at high
  omega

/-- Any single residue class modulo T coprime to five suffices,
even if all its members are coprime to six. -/
theorem ClassCover.bound (h : ClassCover u v T r a b) (g : Rank.Star u v)
    (pos : 0<T) (cp : Nat.Coprime 5 T) (n : Nat) :
    weight u v n+2 ≤ (2^a*3^b)*T + max 3 (2^a*3^b) := by
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨x,_,rem,_,_,all⟩ := slab (a := a) (b := b) (L := 0) (R := 1) g pos cp
    (D := 2^a*3^b) rfl (n := n) (by simpa using high) r
  obtain ⟨i,j,li,lj,z⟩ := h x rem
  have tall := all 0 (by decide) i j li lj
  rw [Nat.mul_zero,Nat.add_zero] at tall
  exact weight_pos.mp (Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (by decide))
    tall) z

theorem bounded_iff_class (g : Rank.Star u v) (pos : 0<T) (cp : Nat.Coprime 5 T)
    (r : Nat) : (∃ M, ∀ x, weight u v x ≤ M) ↔ ∃ a b, ClassCover u v T r a b := by
  constructor
  · rintro ⟨M,h⟩
    obtain ⟨a,b,_,p⟩ := class_of_bound h T r
    exact ⟨a,b,p⟩
  rintro ⟨a,b,h⟩
  exact ⟨_,fun x => Nat.le_trans (Nat.le_add_right _ 2) (h.bound g pos cp x)⟩

/-- A zero-free rectangular test, repeated on any requested number
of steps in one fixed residue class. The first base x can also be
required to exceed any prescribed cutoff. -/
theorem blank_iff (g : Rank.Star u v) (pos : 0<T) (cp : Nat.Coprime 5 T) (r : Nat) :
    Unbounded u v ↔ ∀ a b L B : Nat, ∃ x, B < x ∧ x%T=r%T ∧
      ∀ l, l ≤ L → ∀ i j, i ≤ a → j ≤ b →
        value u v ((x+5*T*l)*(2^i*3^j)) ≠ 0 := by
  constructor
  · intro h a b L B
    let D := 2^a*3^b
    let R := 3*B+1
    obtain ⟨n,high⟩ := h (D*T*(L+1)+max 3 (D*R))
    obtain ⟨x,_,eq,_,_,all⟩ := slab (a := a) (b := b) (L := L) (R := R) g pos cp
      (D := D) rfl (n := n) (by omega) r
    have base := all 0 (by omega) 0 0 (by omega) (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at base
    have := weight_le u v x
    refine ⟨x,by unfold R at base;omega,eq,fun l le i j low short => ?_⟩
    exact weight_pos.mp (Nat.lt_of_lt_of_le (Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (show 0<R by unfold R;omega)) (all l le i j low short))
  intro h M
  apply Classical.byContradiction
  intro absent
  have bound : ∀ n, weight u v n ≤ M := fun n => Nat.le_of_not_gt fun x => absent ⟨n,x⟩
  obtain ⟨a,b,_,test⟩ := class_of_bound bound T r
  obtain ⟨x,_,eq,empty⟩ := h a b 0 0
  obtain ⟨i,j,le,low,z⟩ := test x eq
  exact empty 0 (by decide) i j le low (by simpa using z)

end IMark.Long.EdgeRamp
