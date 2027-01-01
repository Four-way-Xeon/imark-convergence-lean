import IMark.Research.GrowthWeight
import IMark.Research.SparseAlignedBox
import IMark.Research.ShiftCoverCount

/-!
# Unconditional zeros on every progression of multiples prime to five

If the smooth multiples of D·n in a fixed rectangle all miss, the
weight at its top is large. This creates a long ordinary interval.
Choose an endpoint inside it, at a fixed distance D·δ from the top.
The choice is independent of n and δ is not a multiple of five.
The resulting affine alternative gives positive lower density without
any assumption about convergence.
-/

namespace IMark.Long.CoprimeSteps

open OffsetGrid GrowthWeight
open Rank (Star)

variable {u v D k n x a b r t δ : Nat}

def radius (D : Nat) := 39003*(30*D+714)
def cap (D : Nat) := 2*(radius D)^2

/-- The fixed displacement lands on one of the losing flanks.
The congruence modulo five is the only restriction on the step. -/
private theorem displacement (g : Star u v) (hd : ¬ 5 ∣ D) (hD : 0 < D)
    (big : 10*D+238 < 3^k) :
    ∃ δ t, 0 < δ ∧ ¬ 5 ∣ δ ∧ 0 < t ∧ t ≤ D ∧
      D*δ+5*t = 5*(13001*3^k-20)+v := by
  have hv : 0 < v ∧ v < 5 := by unfold Star at g; omega
  obtain ⟨s,lo,hi,mod⟩ := align v hd
  have small : D*s ≤ D*104 := Nat.mul_le_mul_left _ hi
  let z := 13001*3^k-20
  let q := z-1-(D*s-v)/5
  have le := Nat.le_mul_of_pos_left s hD
  have e : 5*q+D*s+5 = 5*z+v := by unfold q z; omega
  let w := s+5*(q/D)
  have dec : D*w+5*(q%D+1) = 5*z+v := by
    have := Nat.div_add_mod q D
    unfold w
    rw [Nat.mul_add,Nat.mul_left_comm D 5]
    omega
  refine ⟨w,q%D+1,by unfold w; omega,?_,by omega,by have := Nat.mod_lt q hD; omega,dec⟩
  intro bad
  have := Nat.dvd_mul_left_of_dvd bad D
  omega

private theorem flank (g : Star u v) (hD : 0 < D) (big : 10*D+238 < 3^k)
    (ht : 0 < t) (hl : t ≤ D) (eq : D*δ+5*t = 5*(13001*3^k-20)+v)
    (dvd : 3^k ∣ x) (high : 39003*3^k ≤ weight u v x) :
    D*δ < x ∧ value u v (x-D*δ) = 0 := by
  let z := 13001*3^k-20
  have zone := zone_of_weight (x := x) (r := z) g (by unfold z; omega)
  have right := zone.left
  have hv : 0 < v ∧ v < 5 := by unfold Star at g; omega
  have gap : D*δ+5*t = 5*z+v := eq
  have H : 5*z = 65005*3^k-100 := by unfold z; omega
  obtain ⟨m,hm⟩ := dvd
  have pm : 65005 ≤ m := by
    by_cases p : 65005 ≤ m
    · exact p
    have := Nat.mul_le_mul_left (3^k) (show m ≤ 65004 by omega)
    omega
  let q := m-65005
  have e : 3^k*q = x-65005*3^k := by
    rw [hm,Nat.mul_comm 65005,← Nat.mul_sub]
  have h := (zone.flanks (k := k) (L := D) g (by unfold z; omega) ht hl q
    (by omega) (by omega)).1
  rw [show x-5*z+5*t-v = x-D*δ by omega] at h
  exact ⟨by omega,h⟩

/-- At most one affine alternative supplements the usual smooth
multipliers. All coefficients are independent of the input n. -/
structure Cover (u v D a b δ : Nat) : Prop where
  bound : 2^a*3^b ≤ cap D
  shift : 0 < δ ∧ ¬ 5 ∣ δ
  hits : ∀ n, 0 < n →
    (∃ i j, i ≤ a ∧ j ≤ b ∧ value u v (D*(2^i*3^j*n)) = 0) ∨
    (δ < 2^a*3^b*n ∧ value u v (D*(2^a*3^b*n-δ)) = 0)

theorem cover (g : Star u v) (hd : ¬ 5 ∣ D) : ∃ a b δ, Cover u v D a b δ := by
  have hD : 0 < D := by omega
  obtain ⟨k,big,small⟩ := next_power (by decide : 1 < 3) (by omega : 0 < 10*D+238)
  obtain ⟨δ,t,hδ,nd,ht,hl,eq⟩ := displacement g hd hD big
  let R := 39003*3^k
  have low : 0 < R := by unfold R; omega
  have large : R ≤ radius D := by unfold R radius; omega
  obtain ⟨a,b,pa,pb,_,cap'⟩ := Aligned.balanced low
  have k_le : k ≤ b := by
    by_cases h : k ≤ b
    · exact h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
    unfold R at pb
    omega
  refine ⟨a,b,δ,Nat.le_trans cap' ?_,⟨hδ,nd⟩,?_⟩
  · rw [cap,Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul large large)
  intro n hn
  let x := 2^a*3^b*(D*n)
  by_cases h : R ≤ weight u v x
  · right
    have dv : 3^k ∣ x := Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 3 k_le) _) _
    obtain ⟨lt,hit⟩ := flank g hD big ht hl eq dv h
    have f : x = D*(2^a*3^b*n) := by unfold x; ac_rfl
    rw [f] at lt hit
    rw [← Nat.mul_sub] at hit
    exact ⟨Nat.lt_of_mul_lt_mul_left lt,hit⟩
  left
  obtain ⟨i,j,hi,hj,z⟩ := Aligned.box_multiple (r := R-1) (a := a) (b := b)
    (x := D*n) (by omega) (by omega) (show weight u v x ≤ R-1 by omega)
  exact ⟨i,j,hi,hj,by rwa [show D*(2^i*3^j*n) = D*n*(2^i*3^j) by ac_rfl]⟩

variable {N : Nat}

/-- The two alternatives at a single index m. The second index is
positive, and belongs to a different residue class modulo five. -/
def Packet (u v D δ m : Nat) : Prop :=
  value u v (D*(5*m)) = 0 ∨ (δ < 5*m ∧ value u v (D*(5*m-δ)) = 0)

instance : DecidablePred (Packet u v D δ) := fun _ => by unfold Packet; infer_instance

theorem Cover.packets (h : Cover u v D a b δ) :
    ShiftCover.Cover (Packet u v D δ) (cap D) := by
  intro x hx
  rcases h.hits (5*x) (by omega) with ⟨i,j,hi,hj,z⟩|⟨p,z⟩
  · have c := Nat.le_trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hj)) h.bound
    exact ⟨i,j,c,Or.inl (by rwa [Nat.mul_left_comm 5])⟩
  rw [Nat.mul_left_comm (2^a*3^b)] at p z
  exact ⟨a,b,h.bound,Or.inr ⟨p,z⟩⟩

private def output (u v D δ n : Nat) :=
  if value u v (D*(5*n)) = 0 then 5*n else 5*n-δ

private theorem Packet.output_spec (h : Packet u v D δ n) (p : 0 < n) :
    0 < output u v D δ n ∧ output u v D δ n ≤ 5*n ∧
      value u v (D*output u v D δ n) = 0 ∧
      (output u v D δ n = 5*n ∨ output u v D δ n+δ = 5*n) := by
  unfold output
  split
  · exact ⟨by omega,Nat.le_refl _,by assumption,Or.inl rfl⟩
  · next e =>
    obtain ⟨a,b⟩ := Or.resolve_left h e
    exact ⟨by omega,by omega,b,Or.inr (by omega)⟩

private theorem count_packets (nd : ¬ 5 ∣ δ) (N : Nat) :
    ShiftCover.count (Packet u v D δ) 1 (N/5) ≤
      ShiftCover.count (fun m => value u v m = 0) D N := by
  let L := (List.range (N/5+1)).filter fun n => decide (0 < n ∧ Packet u v D δ (1*n))
  let f := output u v D δ
  have shape {m : Nat} (hm : m ∈ L) : 0 < f m ∧ f m ≤ N ∧ value u v (D*f m) = 0 ∧
      (f m = 5*m ∨ f m+δ = 5*m) := by
    obtain ⟨r,t⟩ := List.mem_filter.mp hm
    have le := List.mem_range.mp r
    obtain ⟨p,a⟩ := of_decide_eq_true t
    rw [Nat.one_mul] at a
    obtain ⟨s,b,z,e⟩ := a.output_spec p
    exact ⟨s,Nat.le_trans b (by omega),z,e⟩
  have unique : (L.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have base : L.Pairwise (· ≠ ·) :=
      List.Pairwise.filter _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    apply List.Pairwise.imp_of_mem _ base
    intro i j hi hj ne eq
    have := (shape hi).2.2.2
    have := (shape hj).2.2.2
    omega
  have sub : L.map f ⊆ (List.range (N+1)).filter
      (fun n => decide (0 < n ∧ value u v (D*n) = 0)) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
    obtain ⟨p,q,z,_⟩ := shape hm
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨p,z⟩⟩
  simpa only [List.length_map,L,ShiftCover.count] using unique.length_le_of_subset sub

/-- A finite-prefix bound on the indices 1 through N. -/
theorem count (g : Star u v) (hd : ¬ 5 ∣ D) (N : Nat) :
    N/(15*cap D) ≤ ShiftCover.count (fun m => value u v m = 0) D N := by
  obtain ⟨a,b,δ,h⟩ := cover g hd
  have q := h.packets.count (by decide : 0 < 1) (N/5)
  rw [Nat.div_div_eq_div_mul,show 5*(cap D*3) = 15*cap D by omega] at q
  exact Nat.le_trans q (count_packets h.shift.2 N)

/-- A simpler quadratic denominator, common to both games. -/
theorem quadratic (g : Star u v) (hd : ¬ 5 ∣ D) (N : Nat) :
    N/(25261733652174720*D^2) ≤ ShiftCover.count (fun m => value u v m = 0) D N := by
  apply Nat.le_trans _ (count g hd N)
  have hD : 0 < D := by omega
  have le : radius D ≤ 29018232*D := by unfold radius; omega
  have bound := Nat.mul_le_mul_left 30 (Nat.mul_le_mul le le)
  rw [show 29018232*D*(29018232*D) = 29018232*29018232*(D*D) by ac_rfl] at bound
  apply Nat.div_le_div_left
  · rw [cap,Nat.pow_two,Nat.pow_two]
    omega
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide)
    (Nat.pow_pos (by unfold radius; omega)))

end IMark.Long.CoprimeSteps
