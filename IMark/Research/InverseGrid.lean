import IMark.Research.InverseCompact
import IMark.Research.RankTwo
import IMark.Research.Tracks

/-!
# Negative offsets from simultaneous powers of two and three

A row at integer exponents (i,j) records the true losing bits at
the centre and to its left. In finite samples the centre is
`5*q*2^(n+i)*3^(n+j)`. Requiring a single common n and q throughout
each finite box keeps track of which arrays come from the game.
-/

namespace IMark.Long.Inverse

open Rank

variable {u v K n q t : Nat} {i j : Int} {X : Plane} {Q : Nat → Prop}

def center (n q : Nat) (i j : Int) : Nat :=
  5*q*2^((n:Int)+i).toNat*3^((n:Int)+j).toNat

theorem origin (n q : Nat) : center n q 0 0 = 5*6^n*q := by
  simp only [center,Int.add_zero,Int.toNat_natCast]
  rw [show (6:Nat) = 2*3 by rfl,Nat.mul_pow]
  ac_rfl

def picture (u v n q : Nat) : Plane :=
  fun i j t => bit 0 (value u v) (center n q i j-t)

def Fits (u v K n q : Nat) (X : Plane) :=
  ∀ i j : Int, ∀ t : Nat, i.natAbs ≤ K → j.natAbs ≤ K → t ≤ K →
    picture u v n q i j t = X i j t

def Limit (u v : Nat) (Q : Nat → Prop) (X : Plane) :=
  ∀ K, ∃ n q, 2*K+1 ≤ n ∧ 0 < q ∧ Q q ∧ Fits u v K n q X

abbrev Real (u v : Nat) (X : Plane) := Limit u v (fun _ => True) X
abbrev Smooth (u v : Nat) (X : Plane) := Limit u v (fun q => q = 1) X

theorem smooth_exists (u v : Nat) : ∃ X, Smooth u v X := by
  let D := fun n => Sample.mk (picture u v n 1) (fun _ => false)
  obtain ⟨L,lim⟩ := compact D
  refine ⟨L.grid,fun K => ?_⟩
  obtain ⟨n,hn,eq⟩ := lim K (2*K+1)
  exact ⟨n,1,hn,by decide,rfl,fun i j t hi hj ht => (eq i j t hi hj ht).1⟩

theorem Limit.real (a : Limit u v Q X) : Real u v X := by
  intro K
  obtain ⟨n,q,hn,hq,_,h⟩ := a K
  exact ⟨n,q,hn,hq,trivial,h⟩

def gate (X : Plane) (i j : Int) (t : Nat) : Bool :=
  (decide (2 ∣ t) && X (i-1) j (t/2)) || (decide (3 ∣ t) && X i (j-1) (t/3))

def Rule (u v : Nat) (H p : Nat → Bool) (t : Nat) : Prop :=
  p t = !(H t || p (t+u) || p (t+v))

/-- At offset zero the same rule uses both adjacent centre bits. -/
def Law (u v : Nat) (X : Plane) :=
  ∀ i j t, Rule u v (gate X i j) (X i j) t

theorem center_size (hn : 2*K+1 ≤ n) (hq : 0 < q) (hi : i.natAbs ≤ K) :
    K < center n q i j := by
  have p : K ≤ ((n:Int)+i).toNat := by omega
  have a := Nat.lt_of_le_of_lt p Nat.lt_two_pow_self
  have b := Nat.le_mul_of_pos_left (2^((n:Int)+i).toNat) (by omega : 0 < 5*q)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a b)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

theorem center_half (hn : 2*K+1 ≤ n) (hi : i.natAbs ≤ K) :
    center n q i j = 2*center n q (i-1) j := by
  unfold center
  rw [show ((n:Int)+i).toNat = ((n:Int)+(i-1)).toNat+1 by omega,Nat.pow_succ]
  ac_rfl

theorem center_third (hn : 2*K+1 ≤ n) (hj : j.natAbs ≤ K) :
    center n q i j = 3*center n q i (j-1) := by
  unfold center
  rw [show ((n:Int)+j).toNat = ((n:Int)+(j-1)).toNat+1 by omega,Nat.pow_succ]
  ac_rfl

theorem blocked {m : Nat} (pos : 0 < m) :
    block u v 0 m = ((decide (2 ∣ m) && bit 0 (value u v) (m/2)) ||
      (decide (3 ∣ m) && bit 0 (value u v) (m/3))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [block,bit,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (lt|div)
    · omega
    exact IMark.Long.Tracks.gate_cases div
  rintro (⟨d,z⟩|⟨d,z⟩)
  · exact .inr (List.mem_map.mpr ⟨_,mem_divisions.mpr
      ⟨2,by decide,by decide,pos,d,rfl⟩,z⟩)
  exact .inr (List.mem_map.mpr ⟨_,mem_divisions.mpr
    ⟨3,by decide,by decide,pos,d,rfl⟩,z⟩)

theorem Fits.input (a : Fits u v K n q X) (hn : 2*K+1 ≤ n) (hq : 0 < q)
    (hi : i.natAbs < K) (hj : j.natAbs < K) (ht : t ≤ K) :
    block u v 0 (center n q i j-t) = gate X i j t := by
  have large := center_size (j := j) hn hq (Nat.le_of_lt hi)
  have two := center_half (q := q) (j := j) hn (Nat.le_of_lt hi)
  have three := center_third (q := q) (i := i) hn (Nat.le_of_lt hj)
  have l := a (i-1) j (t/2) (by omega) (by omega) (by omega)
  have r := a i (j-1) (t/3) (by omega) (by omega) (by omega)
  unfold picture at l r
  rw [blocked (by omega),gate,← l,← r]
  have e2 : 2 ∣ center n q i j-t ↔ 2 ∣ t := by omega
  have e3 : 3 ∣ center n q i j-t ↔ 3 ∣ t := by omega
  simp only [e2,e3]
  congr 1
  · by_cases even : 2 ∣ t
    · rw [show (center n q i j-t)/2 = center n q (i-1) j-t/2 by omega]
    simp [even]
  by_cases div : 3 ∣ t
  · rw [show (center n q i j-t)/3 = center n q i (j-1)-t/3 by omega]
  simp [div]

theorem Limit.law (a : Limit u v Q X) (g : Star u v) : Law u v X := by
  intro i j t
  let K := i.natAbs+j.natAbs+t+v+1
  have hi : i.natAbs < K := by unfold K;omega
  have hj : j.natAbs < K := by unfold K;omega
  have room : t+v ≤ K := by unfold K;omega
  obtain ⟨n,q,hn,hq,_,f⟩ := a K
  have := g.pos
  have large := center_size (j := j) hn hq (Nat.le_of_lt hi)
  have play := zero_tracks (real_follows g.pos.1 g.pos.2 0) (center n q i j-t) (by omega)
  unfold Rule
  rw [← f.input hn hq hi hj (by omega : t ≤ K),
    ← f i j t (by omega) (by omega) (by omega),
    ← f i j (t+u) (by omega) (by omega) (by omega),
    ← f i j (t+v) (by omega) (by omega) (by omega)]
  unfold picture
  rwa [Nat.sub_sub,Nat.sub_sub] at play

end IMark.Long.Inverse
