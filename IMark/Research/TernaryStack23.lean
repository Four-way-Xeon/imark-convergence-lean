import IMark.Research.TernaryPlay
import IMark.Research.TernaryFences
import IMark.Research.FirstTower23
import IMark.Research.PairedDefs23

/-!
# Turning a persistent gap failure into aligned activity

For (2,3) the first zero in a cell need not be the exact centre.
It lies at most 17 positions of the step-five progression past the
unique multiple of the scale. If the cell fails to be a gap, there
is a hit at *every* ternary level. This supplies the local hypotheses
at a single common centre and all its triples.
-/

namespace IMark.Long.Mantissa

open Rank IMark.Ternary Waves23 Paired23

variable {a b t i x y n T : Nat}

theorem game23 : Star 2 3 := Or.inr ⟨rfl,rfl⟩

abbrev radius23 : Nat := 81000000

theorem Band.zone23 (h : Band 2 3 radius23 a b) (t n : Nat)
    (hl : a*3^t ≤ n) (hr : n ≤ b*3^t) : Zone (5*(n/2)) radius23 := by
  have bnd := h t n hl hr
  have hx := bnd.1
  refine ⟨by omega,?_⟩
  intro z lo up hz
  have hd : 5 ∣ z := by omega
  obtain ⟨k,rfl⟩ := hd
  exact bnd.2 k (by omega) (by omega)

structure Stack (H : Nat) : Prop where
  positive : 0 < H
  aligned : 2*3^7 ∣ H
  zones : ∀ j n, H*3^j ≤ n → n ≤ (H+100)*3^j → Zone (5*(n/2)) radius23
  active : ∀ j, Active (5*H*3^j)

/-- Within a cell containing a hit there is a hit at most seventeen
past its centre. All hits in that cell are on or after the centre. -/
theorem Band.near23 (h : Band 2 3 radius23 a b) (hi : a ≤ i) (hb : i+2 ≤ b)
    (hx : Fence (center 2 3) i T x) (hy : Fence (center 2 3) (i+1) T y)
    (hl : x*3^t ≤ n) (hr : n ≤ y*3^t) (pn : center 2 3 n) :
    2*3^(T+t+7) ∣ (i+1)*3^(T+t) ∧ (i+1)*3^(T+t) ≤ n ∧
      ∃ m, (i+1)*3^(T+t) ≤ m ∧ m ≤ (i+1)*3^(T+t)+17 ∧ center 2 3 m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have lo := hx.lower t
    have up : y*3^t+100 < (i+2)*3^(T+t) := hy.upper t
    have vl : x*3^t+4 < n := Nat.lt_of_not_ge fun he => hx.empty t n hl he pn
    by_cases old : ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ center 2 3 (n-j)
    · obtain ⟨j,j1,j2,pj⟩ := old
      obtain ⟨d,l,e⟩ := ih (n-j) (by omega) (by omega) (by omega) pj
      exact ⟨d,by omega,e⟩
    have lower := Nat.mul_le_mul_right (3^(T+t)) hi
    have upper := Nat.mul_le_mul_right (3^(T+t)) hb
    obtain ⟨H,hd,hn,hn',_⟩ := FirstEvent23.tower_strong (k := n) (t := T+t) h.zone23
      (by omega) (by omega) (fun j j1 j2 pj => old ⟨j,j1,j2,pj⟩) pn
    have div : 3^(T+t) ∣ H := Nat.dvd_trans
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (show T+t ≤ T+t+7 by omega))
        (Nat.dvd_mul_left _ _)) hd
    obtain ⟨q,eq⟩ := div
    rw [Nat.mul_comm] at eq
    have ql : i < q := Nat.lt_of_mul_lt_mul_right (by rw [← eq]; omega)
    have qr : q < i+2 := Nat.lt_of_mul_lt_mul_right (by rw [← eq]; omega)
    rw [show q = i+1 by omega] at eq
    rw [← eq]
    exact ⟨hd,hn,n,hn,hn',pn⟩

theorem Band.stack23 (h : Band 2 3 radius23 a b) (hi : a ≤ i) (hb : i+2 ≤ b)
    (hx : Fence (center 2 3) i T x) (hy : Fence (center 2 3) (i+1) T y)
    (bad : ¬ Gap (center 2 3) 1 x y) : Stack ((i+1)*3^T) := by
  have left : a*3^T ≤ x := by
    have := Nat.mul_le_mul_right (3^T) hi
    have := hx.lo
    omega
  have right : y ≤ b*3^T := by
    have := Nat.mul_le_mul_right (3^T) hb
    have : y+100 < (i+2)*3^T := hy.hi
    omega
  have hits := hy.recurs bad (fun t m lo up p np => by
    have l := Nat.le_trans (Nat.mul_le_mul_right _ left) lo
    have u := Nat.le_trans up (Nat.mul_le_mul_right _ right)
    rw [Nat.mul_assoc, ← Nat.pow_add] at l u
    exact (h.stop game23 (by decide) l u p np).2)
  have act (t : Nat) : 2*3^(T+t+7) ∣ (i+1)*3^(T+t) ∧
      ∃ m, (i+1)*3^(T+t) ≤ m ∧ m ≤ (i+1)*3^(T+t)+17 ∧ center 2 3 m := by
    obtain ⟨n,hl,hr,pn⟩ := hits t
    obtain ⟨hd,_,e⟩ := h.near23 hi hb hx hy hl hr pn
    exact ⟨hd,e⟩
  refine ⟨Nat.mul_pos (by omega) (Nat.pow_pos (by decide)),?_,?_,?_⟩
  · have hd := (act 0).1
    simpa using Nat.dvd_trans
      (Nat.mul_dvd_mul (Nat.dvd_refl 2) (Nat.pow_dvd_pow 3 (show 7 ≤ T+0+7 by omega))) hd
  · intro j n lo up
    have ih : a*3^T ≤ (i+1)*3^T := Nat.mul_le_mul_right _ (by omega)
    have jh : (i+1)*3^T+100 ≤ b*3^T := by
      have e := hy.lo
      omega
    have l := Nat.le_trans (Nat.mul_le_mul_right _ ih) lo
    have u := Nat.le_trans up (Nat.mul_le_mul_right _ jh)
    rw [Nat.mul_assoc, ← Nat.pow_add] at l u
    exact h.zone23 _ _ l u
  · intro j
    rw [Nat.mul_assoc 5, Nat.mul_assoc (i+1), ← Nat.pow_add]
    obtain ⟨_,m,lo,up,hz⟩ := act j
    have lt := hx.upper j
    have rt := hy.lower j
    constructor
    · intro p
      let q := (i+1)*3^(T+j)-20
      have pq : center 2 3 q := by
        unfold center q
        rwa [show 5*((i+1)*3^(T+j)-20) = 5*((i+1)*3^(T+j))-100 by omega]
      have small := (h.near23 hi hb hx hy (t := j) (n := q)
        (by unfold q; omega) (by unfold q; omega) pq).2.1
      unfold q at small
      omega
    · let k := m+20-(i+1)*3^(T+j)
      refine ⟨k,by unfold k; omega,by unfold k; omega,?_⟩
      rwa [show 5*((i+1)*3^(T+j))+5*k-100 = 5*m by unfold k; omega]

end IMark.Long.Mantissa
