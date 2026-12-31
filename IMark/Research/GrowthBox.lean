import IMark.Research.GrowthWeight
import IMark.Research.SlidingGrid

/-!
# Equivalence of perfect sliding windows and unbounded weights

A triangular array of floor quotients with twelve consecutive
maximal windows at every vertex determines compatible phases.
An induction gives a weight of at least 2^k at depth k, without
requiring any divisibility of the original top. Conversely a
single sufficiently heavy position supplies a maximal array on
an exactly divisible nearby progression.
-/

namespace IMark.Long.GrowthBox

open SlidingGrid Density Tracks OffsetGrid
open Rank (Star)

variable {u v n m k L J d r s : Nat}

private theorem modular (g : Star u v) (hd : d = 2 ∨ d = 3) {x y : Nat}
    (hx : (x+u)%5 = s%5) (hy : y%5 = (s+u)%5)
    (fx : ¬ flank u (d*x) r) (fy : ¬ flank u (d*y) r) : (d*s)%5 = r%5 := by
  have table : ∀ i j : Fin 5,
      ¬ flank u (d*((i.val+5-u)%5)) j.val → ¬ flank u (d*((i.val+u)%5)) j.val →
        (d*i.val)%5 = j.val := by
    unfold flank
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl <;> decide +kernel
  have mod (m : Nat) : flank u (d*m) r ↔ flank u (d*(m%5)) (r%5) := by
    have e : (d*(m%5))%5 = (d*m)%5 := by rw [Nat.mul_mod d (m%5),Nat.mod_mod,← Nat.mul_mod]
    unfold flank
    rw [Nat.add_mod (d*m) u,Nat.add_mod (d*(m%5)) u,e]
    omega
  have hu : u ≤ 2 := by unfold Star at g; omega
  rw [mod,show x%5 = (s%5+5-u)%5 by omega] at fx
  rw [mod,show y%5 = (s%5+u)%5 by omega] at fy
  have eq := table ⟨s%5,by omega⟩ ⟨r%5,by omega⟩ fx fy
  change (d*(s%5))%5 = r%5 at eq
  rwa [Nat.mul_mod d (s%5),Nat.mod_mod,← Nat.mul_mod] at eq

/-- The phases of two overlapping pure strips are compatible
with exact quotient moves. It suffices to have 16 symbols upstairs
and 6 downstairs. -/
theorem phase (g : Star u v) (hd : d = 2 ∨ d = 3)
    (top : Pure u v n L r) (bottom : Pure u v (n/d) J s)
    (hl : 15 ≤ L) (hj : 5 ≤ J) : (d*s)%5 = r%5 := by
  let x := n/d+1+(s+10-u-(n/d+1)%5)%5
  let y := n/d+1+(s+u+5-(n/d+1)%5)%5
  have hu : u ≤ 2 := by unfold Star at g; omega
  have hx : (x+u)%5 = s%5 := by unfold x; omega
  have hy : y%5 = (s+u)%5 := by unfold y; omega
  have lx : n/d < x ∧ x ≤ n/d+5 := by unfold x; omega
  have ly : n/d < y ∧ y ≤ n/d+5 := by unfold y; omega
  have zx := (bottom x (by omega) (by omega)).mpr (.inl hx)
  have zy := (bottom y (by omega) (by omega)).mpr (.inr hy)
  have fx : ¬ flank u (d*x) r := fun f => quotient_ne hd (Nat.lt_of_le_of_lt (Nat.zero_le _) lx.1)
    ((top _ (by rcases hd with rfl|rfl <;> omega)
      (by rcases hd with rfl|rfl <;> omega)).mpr f) zx
  have fy : ¬ flank u (d*y) r := fun f => quotient_ne hd (Nat.lt_of_le_of_lt (Nat.zero_le _) ly.1)
    ((top _ (by rcases hd with rfl|rfl <;> omega)
      (by rcases hd with rfl|rfl <;> omega)).mpr f) zy
  exact modular g hd hx hy fx fy

private theorem pos_pow (k : Nat) : 0 < 2^k := Nat.pow_pos (by decide)

/-- At a phase centre in the amplified strip the weight is bounded
below by the distance from the left edge divided by 15. -/
theorem weight_in_strip (g : Star u v) (box : Box u v n k)
    (top : Pure u v n (15*2^k) r) (lo : n ≤ m) (hi : m ≤ n+15*2^k)
    (center : m%5 = r%5) : m ≤ n+15*weight u v m := by
  have nz : value u v m ≠ 0 := by
    intro z
    have hf := (top m lo hi).mp z
    unfold flank at hf
    unfold Star at g
    omega
  have pos := weight_pos.mpr nz
  induction k generalizing n m r with
  | zero =>
    rw [Nat.pow_zero] at hi
    omega
  | succ k ih =>
    by_cases small : m < n+15
    · omega
    obtain ⟨s₂,b₂⟩ := amplify g box.half
    obtain ⟨s₃,b₃⟩ := amplify g box.third
    have p := pos_pow k
    have p' := pos_pow (k+1)
    have e₂ := phase g (.inl rfl) top b₂ (by omega) (by omega)
    have e₃ := phase g (.inr rfl) top b₃ (by omega) (by omega)
    rw [Nat.pow_succ] at hi
    have c₂ : half m%5 = s₂%5 := by unfold half; omega
    have c₃ : third m%5 = s₃%5 := by unfold third; omega
    have z₂ : value u v (half m) ≠ 0 := by
      intro z
      have hf := (b₂ _ (by unfold half; omega) (by unfold half; omega)).mp z
      unfold flank at hf
      unfold Star at g
      omega
    have z₃ : value u v (third m) ≠ 0 := by
      intro z
      have hf := (b₃ _ (by unfold third; omega) (by unfold third; omega)).mp z
      unfold flank at hf
      unfold Star at g
      omega
    have h₂ := ih box.half b₂ (by unfold half; omega) (by unfold half; omega) c₂ z₂
      (weight_pos.mpr z₂)
    have h₃ := ih box.third b₃ (by unfold third; omega) (by unfold third; omega) c₃ z₃
      (weight_pos.mpr z₃)
    rw [weight_eq nz]
    unfold half third at *
    omega

/-- Twelve maximal windows at each floor quotient through depth k
force a weight at least 2^k, near the right edge of the amplified strip. -/
theorem weight_of_box (g : Star u v) (box : Box u v n k) :
    ∃ m, n+15*2^k ≤ m+4 ∧ m ≤ n+15*2^k ∧ 2^k ≤ weight u v m := by
  obtain ⟨r,top⟩ := amplify g box
  let m := n+15*2^k-(n+15*2^k+5-r%5)%5
  have pos := pos_pow k
  have lo : n+15*2^k ≤ m+4 := by unfold m; omega
  have hi : m ≤ n+15*2^k := by unfold m; omega
  have eq : m%5 = r%5 := by unfold m; omega
  have w := weight_in_strip g box top (by omega) hi eq
  exact ⟨m,lo,hi,by omega⟩

def Deep (u v : Nat) := ∀ k, ∃ n, Box u v n k

theorem unbounded_of_deep (g : Star u v) (h : Deep u v) : Unbounded u v := by
  intro k
  obtain ⟨n,box⟩ := h k
  obtain ⟨m,_,_,w⟩ := weight_of_box g box
  exact ⟨m,Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide)) w⟩

open GrowthWeight

variable {A B D h x : Nat}

private theorem two_marks {f : Nat → Nat} {i j : Nat} (lt : i < j) (hi : j < 5)
    (one : f (n+i) = 1) (two : f (n+j) = 1) : 2 ≤ total f n 5 := by
  rw [show 5 = i+(((j-i-1)+((5-j-1)+1))+1) by omega,
    total_add,total,total_add _ (n+i+1),show n+i+1+(j-i-1) = n+j by omega,total]
  omega

/-- A block with both ordinary residues occupied already has the
maximum zero count on all twelve sliding windows. -/
theorem full_of_pair (g : Star u v)
    (hits : ∀ i, i ≤ 15 → i%5 = u ∨ i%5 = v → value u v (n+i) = 0) :
    Full u v n := by
  intro t ht
  have hv : u < 5 ∧ v < 5 ∧ u ≠ v := by unfold Star at g; omega
  let i := (u+5-t%5)%5
  let j := (v+5-t%5)%5
  have li : i < 5 := Nat.mod_lt _ (by decide)
  have lj : j < 5 := Nat.mod_lt _ (by decide)
  have eu : (t+i)%5 = u := by unfold i; omega
  have ev : (t+j)%5 = v := by unfold j; omega
  have one : mark u v (n+t+i) = 1 := by
    rw [Nat.add_assoc]
    exact mark_iff.mpr (hits _ (by omega) (.inl eu))
  have two : mark u v (n+t+j) = 1 := by
    rw [Nat.add_assoc]
    exact mark_iff.mpr (hits _ (by omega) (.inr ev))
  apply Nat.le_antisymm (window_info g _).1
  by_cases lt : i < j
  · exact two_marks lt lj one two
  have ne : i ≠ j := by intro e; rw [e] at eu; omega
  exact two_marks (by omega : j < i) li two one

theorem full_of_frame (g : Star u v) (f : Frame B 4 h D)
    (z : Zone u v (A*B) (A*radius 4 h)) (pos : 0 < A) (lim : A ≤ D) :
    Full u v (A*B) := by
  apply full_of_pair g
  intro i hi residue
  obtain ⟨p,q⟩ := f.flanks g z pos lim (t := i/5+1) (by omega) (by omega)
  unfold Star at g
  rcases residue with e|e
  · rw [show A*B+i = A*B+5*(i/5+1)-v by omega]
    exact p
  · rw [show A*B+i = A*B+5*(i/5+1)-u by omega]
    exact q

private theorem combine (top : Full u v n)
    (two : Box u v (n/2) k) (three : Box u v (n/3) k) : Box u v n (k+1) := by
  intro i j ij
  cases i with
  | zero =>
    cases j with
    | zero => simpa using top
    | succ j =>
      simpa only [Nat.pow_zero,Nat.div_one,Nat.div_div_eq_div_mul,Nat.pow_succ,
        Nat.mul_comm (3^j) 3] using three 0 j (by omega)
  | succ i =>
    simpa only [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
      using two i j (by omega)

theorem box_of_frame (g : Star u v) (f : Frame B 4 h D)
    (z : Zone u v (A*B) (A*radius 4 h)) (pos : 0 < A) (lim : A ≤ D)
    (div : 6^k ∣ A) : Box u v (A*B) k := by
  induction k generalizing A with
  | zero =>
    intro i j ij
    simpa [show i = 0 by omega,show j = 0 by omega] using full_of_frame g f z pos lim
  | succ k ih =>
    obtain ⟨h₆,d₂,d₃⟩ := Grid.divisibility div
    have a₂ : 2 ∣ A := by omega
    have a₃ : 3 ∣ A := by omega
    have e₂ : 2*(A/2*B) = A*B := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' a₂]
    have e₃ : 3*(A/3*B) = A*B := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' a₃]
    apply combine (full_of_frame g f z pos lim)
    · rw [show A*B/2 = A/2*B by omega]
      exact ih (z.half e₂ (by rw [← Nat.mul_assoc,Nat.mul_div_cancel' a₂]; exact Nat.le_refl _))
        (by omega) (by omega) d₂
    · rw [show A*B/3 = A/3*B by omega]
      exact ih (z.third e₃ (by rw [← Nat.mul_assoc,Nat.mul_div_cancel' a₃]; exact Nat.le_refl _))
        (by omega) (by omega) d₃

/-- Every sufficiently heavy position yields a full triangular array
of the prescribed depth in the same residue class. -/
theorem box_of_weight (g : Star u v) (high : 40000000*36^k ≤ weight u v x) :
    ∃ n, 0 < n ∧ n < x ∧ n%5 = x%5 ∧ 6^k ∣ n ∧ Box u v n k := by
  let D := 6^k
  have pos : 0 < D := Nat.pow_pos (by decide)
  have cop : Nat.Coprime 5 D := (by decide : Nat.Coprime 5 6).pow_right k
  have good : ¬ 5 ∣ D := by
    intro hd
    have := cop.dvd_of_dvd_mul_left (show 5 ∣ D*1 by simpa using hd)
    omega
  obtain ⟨h,sz,limit⟩ := next_power (by decide : 1 < 3)
    (show 0 < 2*(D*104+5*4)+30 by omega)
  let r := D*(radius 4 h + (5*3^h+104))
  have bound : r ≤ 11000000*36^k := by
    have right : radius 4 h + (5*3^h+104) ≤ 11000000*D := by unfold radius; omega
    apply Nat.le_trans (Nat.mul_le_mul_left D right)
    have eq : D*D = 36^k := by unfold D; rw [← Nat.mul_pow]
    rw [Nat.mul_left_comm D,eq]
    exact Nat.le_refl _
  have pd : 0 < 36^k := Nat.pow_pos (by decide)
  have z := zone_of_weight (r := r) g (x := x) (by omega)
  have left := z.left
  obtain ⟨B,f,lo,hi,eq⟩ := choose_base (x-5*r) good pos sz
  have e : r = D*radius 4 h + D*(5*3^h+104) := Nat.mul_add _ _ _
  have w := Nat.le_mul_of_pos_left (radius 4 h) pos
  have wide : 0 < radius 4 h := by unfold radius; omega
  have sub : Zone u v (D*B) (D*radius 4 h) := z.sub (by omega) (by omega) eq
  exact ⟨D*B,by omega,by omega,by omega,⟨B,rfl⟩,
    box_of_frame g f sub pos (Nat.le_refl D) (Nat.dvd_refl D)⟩

theorem deep_iff (g : Star u v) : Deep u v ↔ Unbounded u v := by
  refine ⟨unbounded_of_deep g,?_⟩
  intro h k
  obtain ⟨x,high⟩ := h (40000000*36^k)
  obtain ⟨n,_,_,_,_,box⟩ := box_of_weight g (Nat.le_of_lt high)
  exact ⟨n,box⟩

/-- Perfect local windows at floor quotients and nonzero single
values at exact quotients give equivalent unbounded-depth criteria. -/
theorem deep_iff_exact (g : Star u v) : Deep u v ↔ Grid.Deep u v := by
  rw [deep_iff g,← OffsetGrid.deep_iff_unbounded]
  exact OffsetGrid.deep_iff_exact g.pos.1 g.pos.2 (by unfold Star at g; omega)

theorem consequences (g : Star u v) (h : Deep u v) :
    (¬ ∃ c, PaperBound u v c) ∧ (∀ W, W^2 ≤ 540^2 * Complexity.factorCount u v W) ∧
      ∀ b, 1 < b → ¬ Complexity.Automatic b (value u v) :=
  GrowthWeight.unbounded_consequences g (unbounded_of_deep g h)

end IMark.Long.GrowthBox
