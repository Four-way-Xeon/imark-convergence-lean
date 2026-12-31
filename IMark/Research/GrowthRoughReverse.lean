import IMark.Research.GrowthRoughCount
import IMark.Research.GrowthRoughModel

/-!
# A shortfall near every exceptional high value

If the thirteen windows starting from n-4 through n+8 are full,
their common phase fixes all zero positions needed from n-4 to
n+12. One additional full window at each legal quotient excludes
all exceptional high values at n.
-/

namespace IMark.Long.GrowthRough

open Density PhaseDensity Tracks
open Rank (Star)

variable {u v n m d q r s : Nat}

private theorem same {x y a b : Nat} (hx : x%5 = y%5) (ha : a%5 = b%5) :
    flank u x a ↔ flank u y b := by
  unfold flank
  rw [Nat.add_mod x u,Nat.add_mod y u,Nat.add_mod a u,Nat.add_mod b u,hx,ha]

set_option maxHeartbeats 5000000 in
private theorem residues (g : Star u v) (hd : d = 2 ∨ d = 3)
    (free : ∀ k, k < 5 → flank u (q+k) s → ¬ flank u (d*(q+k)) r)
    (off : ¬ flank u (d*q) r) (side : (d*q)%5 ≠ r%5) : flank u q s := by
  have table : ∀ a b c : Fin 5,
      (∀ k : Fin 5, flank u (a.val+k.val) b.val → ¬ flank u (d*(a.val+k.val)) c.val) →
      ¬ flank u (d*a.val) c.val → (d*a.val)%5 ≠ c.val → flank u a.val b.val := by
    unfold flank
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl <;> decide +kernel
  have mul (k : Nat) : (d*(q%5+k))%5 = (d*(q+k))%5 := by
    rw [Nat.mul_mod,Nat.mul_mod d (q+k),Nat.add_mod (q%5) k,Nat.mod_mod,← Nat.add_mod]
  have eq : (d*(q%5))%5 = (d*q)%5 := by simp
  apply (same (x := q%5) (a := s%5) (Nat.mod_mod _ _) (Nat.mod_mod _ _)).mp
  refine table ⟨q%5,by omega⟩ ⟨s%5,by omega⟩ ⟨r%5,by omega⟩ ?_ ?_ ?_
  · intro k h h'
    exact free k.val k.isLt ((same (by simp [Nat.add_mod]) (Nat.mod_mod _ _)).mp h)
      ((same (mul _) (Nat.mod_mod _ _)).mp h')
  · exact fun hf => off ((same eq (Nat.mod_mod _ _)).mp hf)
  · exact fun e => side (eq.symm.trans e)

private theorem child (g : Star u v) (hd : d = 2 ∨ d = 3) (div : d ∣ n) (hn : 6 ≤ n)
    (part : Pattern u v (n-4) (n+12) r) (low : window u v (n/d) = 2)
    (off : ¬ flank u n r) (side : n%5 ≠ r%5) : value u v (n/d) = 0 := by
  obtain ⟨s,p⟩ := (window_info g (n/d)).2 low
  have eq := Nat.mul_div_cancel' div
  apply p _ (by omega) (by omega)
  apply residues (d := d) (r := r) g hd _ (by rwa [eq]) (by rwa [eq])
  intro k hk hs hr
  exact quotient_ne hd (by rcases hd with rfl|rfl <;> omega)
    (part _ (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega) hr)
    (p _ (by omega) (by omega) hs)

private theorem limited {a b : Nat} (hs : a = 0 ∨ b = 0) {l : List Nat}
    (hl : ∀ z ∈ l, z = 0) : mex (a::b::l) ≤ 2 := by
  apply Nat.le_of_not_gt
  intro h
  have one := mem_of_lt_mex (show 1 < mex (a::b::l) by omega)
  have two := mem_of_lt_mex h
  simp only [List.mem_cons] at one two
  grind

/-- The two prescribed rows of zeros suffice. Neither of their phases
is supplied, nor is their agreement assumed. -/
theorem ordinary_of_full (g : Star u v) (hn : 6 ≤ n)
    (upper : ∀ m, n-4 ≤ m → m ≤ n+8 → window u v m = 2)
    (lower : ∀ d, d = 2 ∨ d = 3 → d ∣ n → window u v (n/d) = 2) :
    rough u v n = 0 := by
  obtain ⟨r,p⟩ := full_pattern g (by omega : n-4 ≤ n+8) upper
  have hs : u ≤ 2 ∧ v ≤ 4 := by unfold Star at g; omega
  unfold rough
  apply ite_eq_right
  rintro ⟨high,bad⟩
  have off : ¬ flank u n r := fun h => Nat.ne_of_gt (show 0 < value u v n by omega)
    (p _ (by omega) (by omega) h)
  have side : n%5 ≠ r%5 := by
    intro eq
    have a := p (n-u) (by omega) (by omega)
      (by unfold flank; unfold Star at g; omega)
    have b := p (n-v) (by omega) (by omega)
      (by unfold flank; unfold Star at g; omega)
    omega
  have small : value u v n ≤ 2 := by
    rw [real_follows g.pos.1 g.pos.2 0 _ (by omega)]
    apply limited
    · have z : flank u (n-v) r ∨ flank u (n-u) r := by
        unfold flank at *
        rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
      exact z.imp (p _ (by omega) (by omega)) (p _ (by omega) (by omega))
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨d,hd,_,_,div,rfl⟩ := mem_divisions.mp ha
    simp at hd
    exact child g hd div hn p (lower _ hd div) off side
  omega

def related (d n m : Nat) :=
  if d = 0 then n-4 ≤ m ∧ m ≤ n+8 else m = n/(d+1)

theorem high_witness (g : Star u v) (hn : 6 ≤ n) (h : 0 < rough u v n) :
    ∃ d m, d < 3 ∧ related d n m ∧ 0 < deficit u v m := by
  apply Classical.byContradiction
  intro none
  have ok (d m : Nat) (hd : d < 3) (hm : related d n m) : window u v m = 2 := by
    have bound := (window_info g m).1
    have zero : ¬ 0 < deficit u v m := fun e => none ⟨d,m,hd,hm,e⟩
    unfold deficit at zero
    omega
  rw [ordinary_of_full g hn (fun m lo hi => ok 0 m (by decide) ⟨lo,hi⟩) (by
    intro d hd _
    apply ok (d-1) _ (by omega)
    rw [related,ite_eq_right (by omega),Nat.sub_add_cancel (by omega)])] at h
  omega

theorem rough_comparison (g : Star u v) : Comparison (rough u v) (deficit u v) 78 := by
  intro A N lo
  apply witnesses (D := 3) (P := 13) related (fun n => by unfold rough; split <;> decide)
  · intro n hn hi loss
    obtain ⟨d,m,hd,seen,paid⟩ := high_witness g (by omega) loss
    refine ⟨d,m,hd,?_,?_,paid,seen⟩ <;>
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;>
      simp [related] at seen <;> omega
  intro d n n' m hd _ gap h h'
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;>
    simp [related] at h h' <;> omega

end IMark.Long.GrowthRough
