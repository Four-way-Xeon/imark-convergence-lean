import IMark.Research.Cone23
import IMark.Research.FiveTest

/-!
# Separating the residue classes of unbounded projection weights

A heavy class gives entire squares in that same phase. A heavy
nonzero class visits all four nonzero classes by successive halving.
In this case each progression of step divisible by five has arbitrarily
late long constant runs of either outcome. In particular the games
converge pointwise but admit no uniform bound.

For the second game the sparse-exception criterion holds phase by phase.
-/

namespace IMark.Long.ConePhase

open OffsetGrid GrowthSquare GrowthWeight Tracks Rank

variable {u v r s a b n k L : Nat}

def Heavy (u v r : Nat) := ∀ K, ∃ n, n%5 = r ∧ K < weight u v n

theorem Heavy.small (h : Heavy u v r) : r < 5 := by
  obtain ⟨n,rfl,_⟩ := h 0
  omega

theorem Heavy.all (h : Heavy u v r) : OffsetGrid.Unbounded u v := by
  intro k
  obtain ⟨x,_,high⟩ := h k
  exact ⟨x,high⟩

theorem Heavy.rotate (h : Heavy u v r) : Heavy u v ((3*r)%5) := by
  intro k
  obtain ⟨x,hx,high⟩ := h (2*k+18)
  have lim := weight_le u v x
  have large : 5 ≤ x := by omega
  have hz := weight_pos.mp (show 0 < weight u v x by omega)
  rw [weight_eq hz] at high
  refine ⟨half x,?_,by omega⟩
  unfold half
  rw [← hx]
  omega

theorem Heavy.units (h : Heavy u v r) (hr : 0 < r) (lo : 0 < s) (hi : s < 5) :
    Heavy u v s := by
  have lt := h.small
  have table : ∀ i j : Fin 5, 0 < i.val → 0 < j.val →
      j.val = i.val ∨ j.val = (3*i.val)%5 ∨ j.val = (3*((3*i.val)%5))%5 ∨
      j.val = (3*((3*((3*i.val)%5))%5))%5 := by decide +kernel
  have e : s = r ∨ s = (3*r)%5 ∨ s = (3*((3*r)%5))%5 ∨
      s = (3*((3*((3*r)%5))%5))%5 := table ⟨r,lt⟩ ⟨s,hi⟩ hr lo
  rcases e with e|e|e|e
  · exact e.symm ▸ h
  · exact e.symm ▸ h.rotate
  · exact e.symm ▸ h.rotate.rotate
  exact e.symm ▸ h.rotate.rotate.rotate

private theorem six (k : Nat) : 6^k%5 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- Framing a whole rectangle preserves the residue because 6 is
one modulo five. -/
private theorem frame (g : Star u v) (h : Heavy u v r) (k L R : Nat) :
    ∃ B m, R < B ∧ B%5 = r ∧ Frame B L m (6^k) ∧
      Zone u v (place B k k) (place (GrowthWeight.radius L m) k k) := by
  let D := 6^k
  have pd : 0 < D := Nat.pow_pos (by decide)
  have md : D%5 = 1 := six k
  let m := 2*(D*104+5*L)+30
  let q := D*GrowthWeight.radius L m + D*(5*3^m+104) + D*R
  obtain ⟨x,res,high⟩ := h (3*q+13)
  have z := zone_of_weight (r := q) g (Nat.le_of_lt high)
  have left := z.left
  obtain ⟨B,f,lo,hi,eq⟩ := choose_base (L := L) (x-5*q) (by omega : ¬ 5 ∣ D) pd
    (Nat.lt_pow_self (n := m) (by decide : 1 < 3))
  have lt : D*R < D*B := by unfold q at *; omega
  refine ⟨B,m,(Nat.mul_lt_mul_left pd).mp lt,?_,f,?_⟩
  · rw [Nat.mul_mod,md,Nat.one_mul,Nat.mod_mod] at eq
    omega
  unfold place
  rw [← Nat.mul_pow]
  change Zone u v (D*B) (D*GrowthWeight.radius L m)
  exact z.sub (by unfold q at *; omega) (by unfold q at *; omega) eq

private theorem lower {B R i j : Nat}
    (h : Zone u v (place B k k) (place R k k)) (hi : i ≤ k) (hj : j ≤ k) :
    Zone u v (place B i j) (place R i j) := by
  have row (a) (ha : i ≤ a) : Zone u v (place B a k) (place R a k) →
      Zone u v (place B i k) (place R i k) := by
    induction a with
    | zero => rw [show i = 0 by omega]; exact id
    | succ a ih =>
      by_cases e : i = a+1
      · rw [e]; exact id
      rw [up_two,up_two]
      exact fun p => ih (by omega) (p.half rfl (Nat.le_refl _))
  have col (b) (hb : j ≤ b) : Zone u v (place B i b) (place R i b) →
      Zone u v (place B i j) (place R i j) := by
    induction b with
    | zero => rw [show j = 0 by omega]; exact id
    | succ b ih =>
      by_cases e : j = b+1
      · rw [e]; exact id
      rw [up_three,up_three]
      exact fun p => ih (by omega) (p.third rfl (Nat.le_refl _))
  exact col k hj (row k hi h)

/-- One square origin in the prescribed residue class, as far out
as desired. Each vertex carries the entire requested ordinary word. -/
theorem Heavy.square (h : Heavy u v r) (g : Star u v) (k L R : Nat) :
    ∃ B, R < B ∧ B%5 = r ∧ Everywhere (Ordinary u v L) B (k+1) := by
  obtain ⟨B,m,lb,res,f,z⟩ := frame g h k (L+5) R
  refine ⟨B,lb,res,?_⟩
  intro i j hi hj
  have lim : 2^i*3^j ≤ 6^k := by
    rw [show 6^k = 2^k*3^k by rw [← Nat.mul_pow]]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have sub := lower (i := i) (j := j) z (by omega) (by omega)
  have hits (t) (ht : t ≤ L+4) (e : t%5 = u ∨ t%5 = v) :
      value u v (place B i j+t) = 0 := by
    obtain ⟨p,q⟩ := f.flanks g sub (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      lim (t := t/5+1) (by omega) (by omega)
    unfold place
    unfold Star at g
    rcases e with e|e
    · rw [show 2^i*3^j*B+t = 2^i*3^j*B+5*(t/5+1)-v by omega]
      exact p
    rw [show 2^i*3^j*B+t = 2^i*3^j*B+5*(t/5+1)-u by omega]
    exact q
  intro t ht
  refine ⟨?_,hits _ (by omega)⟩
  intro hz
  by_cases one : (t+u)%5 = u ∨ (t+u)%5 = v
  · have bad := hits _ (by unfold Star at g; omega) one
    rw [← Nat.add_assoc] at bad
    exact False.elim (add_u_ne g.pos.1 hz bad)
  by_cases two : (t+v)%5 = u ∨ (t+v)%5 = v
  · have bad := hits _ (by unfold Star at g; omega) two
    rw [← Nat.add_assoc] at bad
    exact False.elim (add_v_ne (Nat.lt_trans g.pos.1 g.pos.2) hz bad)
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem square_iff (g : Star u v) :
    Heavy u v r ↔ ∀ k, ∃ x, 0 < x ∧ x%5 = r ∧
      ∀ i j, i ≤ k → j ≤ k → value u v (place x i j) ≠ 0 := by
  constructor
  · intro h k
    obtain ⟨x,hx,res,sq⟩ := h.square g k 0 0
    refine ⟨x,hx,res,?_⟩
    intro i j hi hj z
    have e := (sq i j (by omega) (by omega) 0 (by decide)).mp z
    have := g.pos
    omega
  intro h k
  obtain ⟨x,hx,res,sq⟩ := h k
  have clear : Grid.Clear u v (place x k k) k := by
    intro i j ij
    rw [divide x (by omega) (by omega)]
    exact sq _ _ (by omega) (by omega)
  have aligned : place x k k = 6^k*x := by unfold place; rw [← Nat.mul_pow]
  have le : k ≤ Grid.radius k := by
    suffices ∀ i, i ≤ Grid.radius i from this k
    intro i
    induction i with
    | zero => simp [Grid.radius]
    | succ i ih => rw [Grid.radius]; omega
  refine ⟨place x k k,?_,Nat.lt_of_le_of_lt le (Clear.of_exact ?_ clear).lower⟩
  · rw [aligned,Nat.mul_mod,six,Nat.one_mul,Nat.mod_mod,res]
  rw [aligned]
  exact Nat.dvd_mul_right _ _

variable {D : Nat}

/-- Every positive-step progression sees arbitrarily late copies of
the corresponding periodic sample in the prescribed phase. -/
theorem Heavy.segment (h : Heavy u v r) (g : Star u v) (hd : 0 < D)
    (a L A : Nat) :
    ∃ m, A < m ∧ 5 ∣ m ∧ ∀ i, i ≤ L →
      (value u v ((m+i)*D+a) = 0 ↔ (i*D+a+5-r)%5 = u ∨ (i*D+a+5-r)%5 = v) := by
  let W := (5*(A+1)+L)*D+a
  obtain ⟨x,hx,res,sq⟩ := h.square g 0 W 0
  have ord : Ordinary u v W x := by
    simpa [place] using sq 0 0 (by decide) (by decide)
  let q := x/(5*D)
  let m := 5*(q+(A+1))
  have hm : 5 ∣ m := Nat.dvd_mul_right _ _
  have late : A < m := Nat.le_trans (Nat.le_add_left (A+1) q)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
  refine ⟨m,late,hm,?_⟩
  intro i hi
  let y := (m+i)*D+a
  have base : 5*D*q ≤ x ∧ x < 5*D*q+5*D := by
    have := Nat.div_add_mod x (5*D)
    have := Nat.mod_lt x (show 0 < 5*D by omega)
    unfold q
    omega
  have eq : y = 5*D*q+(5*(A+1)+i)*D+a := by
    unfold y m
    rw [Nat.mul_add 5, Nat.add_assoc, Nat.add_mul, Nat.mul_right_comm 5]
  have low : x ≤ y := by
    have l := Nat.mul_le_mul_right D (by omega : 5 ≤ 5*(A+1)+i)
    omega
  have high : y ≤ x+W := by
    have lim := Nat.mul_le_mul_right D (Nat.add_le_add_left hi (5*(A+1)))
    unfold W
    omega
  have test := ord (y-x) (by omega)
  rw [Nat.add_sub_of_le low] at test
  have md : 5 ∣ m*D := Nat.dvd_mul_right_of_dvd hm D
  have hr := h.small
  have he : (y-x)%5 = (i*D+a+5-r)%5 := by
    have decomp : y = m*D+i*D+a := by unfold y; rw [Nat.add_mul]
    omega
  rwa [he] at test

private theorem choose (g : Star u v) (a : Nat) (b : Bool) :
    ∃ s, 0 < s ∧ s < 5 ∧
      ((a+5-s)%5 = u ∨ (a+5-s)%5 = v ↔ b = true) := by
  have table : ∀ i : Fin 5, ∀ z : Bool, ∃ j : Fin 5, 0 < j.val ∧
      ((i.val+5-j.val)%5 = u ∨ (i.val+5-j.val)%5 = v ↔ z = true) := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨j,hj,t⟩ := table ⟨a%5,by omega⟩ b
  refine ⟨j,hj,j.isLt,?_⟩
  have e : (a+5-j.val)%5 = (a%5+5-j.val)%5 := by omega
  rw [e]
  exact t

/-- In one nonzero heavy class all residues on every progression
whose step is a positive multiple of five carry long constant blocks
of both outcomes. -/
theorem Heavy.blocks (h : Heavy u v r) (g : Star u v) (hr : 0 < r)
    (hd : 0 < D) (dv : 5 ∣ D) (a L A : Nat) (b : Bool) :
    ∃ m, A < m ∧ 5 ∣ m ∧ ∀ i, i ≤ L →
      (value u v ((m+i)*D+a) = 0 ↔ b = true) := by
  obtain ⟨s,lo,hi,out⟩ := choose g a b
  obtain ⟨m,late,div,sample⟩ := (h.units hr lo hi).segment g hd a L A
  refine ⟨m,late,div,?_⟩
  intro i bound
  have d : 5 ∣ i*D := Nat.dvd_mul_left_of_dvd dv i
  rw [sample i bound,show (i*D+a+5-s)%5 = (a+5-s)%5 by omega]
  exact out

/-- The nonzero branch settles both questions in opposite ways. -/
theorem Heavy.intermediate (h : Heavy u v r) (g : Star u v) (hr : 0 < r) :
    Pointwise u v ∧ ¬ ∃ c, PaperBound u v c := by
  refine ⟨(Stars.pointwise_iff_five g).mpr ?_,
    OffsetGrid.no_bound g.pos.1 g.pos.2 (by unfold Star at g; omega) h.all⟩
  intro N
  obtain ⟨m,hm,_,all⟩ := h.blocks g hr (D := 5) (by decide) (by decide) 0 0 N true
  exact ⟨m*5,by omega,by omega,(all 0 (by decide)).mpr rfl⟩

private theorem aligned (n : Nat) : 2^(4*n)%5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem heavy_of_sparse (h : Cone23.SparseRun r) (hr : r < 5) : Heavy 2 3 r := by
  intro n
  let k := 4*(n+1)
  obtain ⟨a,w,ha,small⟩ := h (2*k+1)
  obtain ⟨p,hp,_,good⟩ := Cone23.recover small
  have high := Cone23.weight good hr (by omega)
  have big : k < 2^k := Nat.lt_pow_self (by decide)
  refine ⟨GrowthLadder.vertex (6*(5*p+r)) k k,?_,by unfold k at *; omega⟩
  unfold GrowthLadder.vertex
  rw [Nat.mul_mod,aligned, Nat.one_mul,Nat.mod_mod,Nat.mul_mod,six,
    Nat.one_mul,Nat.mod_mod]
  omega

theorem Heavy.complete (h : Heavy 2 3 r) : Cone23.Complete r := by
  intro N A
  obtain ⟨x,hx,res,sq⟩ := h.square (.inr ⟨rfl,rfl⟩) N (10*6^N+5) (5*A)
  have hr := h.small
  let q := x/5
  refine ⟨q+1,by unfold q; omega,?_⟩
  intro j hj t ht
  have ordinary := sq j j (by omega) (by omega)
  unfold place at ordinary
  rw [← Nat.mul_pow] at ordinary
  let y := 5*(6^j*(q+1)+t)+r
  have shift : 6^j*x = 5*(6^j*q)+6^j*r := by
    have eq : 5*q+r = x := by unfold q; omega
    conv => lhs; rhs; rw [← eq]
    rw [Nat.mul_add,Nat.mul_left_comm]
  have l := Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos (n := j) (by decide : 0 < 6))
  have m : 6^j*r%5 = r := by
    rw [Nat.mul_mod,six,Nat.one_mul,Nat.mod_mod,Nat.mod_eq_of_lt hr]
  have upper := Nat.pow_le_pow_right (by decide : 0 < 6) hj
  have yy : y = 5*(6^j*q+6^j+t)+r := by unfold y; rw [Nat.mul_succ]
  apply (Cone23.pass _ _).mpr
  change value 2 3 (y-1) ≠ 0 ∧ value 2 3 (y+1) ≠ 0
  have prevent (z : Nat) (lower : 6^j*x ≤ z) (high : z ≤ 6^j*x+(10*6^N+5))
      (md : (z-6^j*x)%5 ≠ 2 ∧ (z-6^j*x)%5 ≠ 3) : value 2 3 z ≠ 0 := by
    have hz := ordinary (z-6^j*x) (by omega)
    rw [Nat.add_sub_of_le lower] at hz
    exact fun bad => (hz.mp bad).elim md.1 md.2
  constructor <;> apply prevent <;> omega

theorem sparse_iff (hr : r < 5) : Cone23.SparseRun r ↔ Heavy 2 3 r :=
  ⟨fun h => heavy_of_sparse h hr,fun h => h.complete.sparse⟩

theorem complete_iff (hr : r < 5) : Cone23.Complete r ↔ Heavy 2 3 r :=
  ⟨fun h => heavy_of_sparse h.sparse hr,Heavy.complete⟩

/-- One nonzero phase with sufficiently sparse exceptions implies
arbitrarily late full trees for each of the four nonzero phases. -/
theorem nonzero (h : Cone23.SparseRun r) (lo : 0 < r) (hi : r < 5) :
    Pointwise 2 3 ∧ (¬ ∃ c, PaperBound 2 3 c) ∧
      ∀ s, 0 < s → s < 5 → Cone23.Complete s := by
  have heavy := heavy_of_sparse h hi
  have p := heavy.intermediate (.inr ⟨rfl,rfl⟩) lo
  exact ⟨p.1,p.2,fun _ a b => (heavy.units lo a b).complete⟩

end IMark.Long.ConePhase
