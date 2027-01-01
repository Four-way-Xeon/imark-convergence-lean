import IMark.Research.Tracks

/-!
# Residues of even losing heaps outside the multiples of three

Suppose u and v are odd multiples of three, equal modulo four.
Write w = u+v and d = v-u. Without any restriction on v/u, every
even losing heap not divisible by three has residue r modulo w
with r < u and 4 dividing r. A subtraction fork can introduce a
new residue only midway between two earlier residues r-d and r+d.
-/

namespace IMark.Long.ThirdResidues

open Tracks

variable {u v n m : Nat}

structure Same (u v : Nat) : Prop where
  pos : 0 < u
  lt : u < v
  odd : u%2 = 1
  equal : v%4 = u%4
  left : 3 ∣ u
  right : 3 ∣ v

def Hit (u v n : Nat) := ¬3 ∣ n ∧ 2 ∣ n ∧ value u v n = 0

def Range (u v n : Nat) := n%(u+v) < u ∧ 4 ∣ n%(u+v)

private theorem odd_cause (g : Same u v) (unit : ¬3 ∣ m) (odd : ¬2 ∣ m)
    (win : value u v m ≠ 0) :
    (u ≤ m ∧ Hit u v (m-u)) ∨ (v ≤ m ∧ Hit u v (m-v)) := by
  rw [value_eq] at win
  have zero : 0 ∈ (moves u v m).map (value u v) :=
    mem_of_lt_mex (Nat.pos_of_ne_zero win)
  obtain ⟨q,hq,z⟩ := List.mem_map.mp zero
  have div : q ∉ divisions [2,3] m := by
    intro e
    obtain ⟨d,hd,_,_,dv,_⟩ := mem_divisions.mp e
    simp at hd
    rcases hd with rfl|rfl <;> omega
  have options : (u ≤ m ∧ q=m-u) ∨ (v ≤ m ∧ q=m-v) := by
    unfold moves IMark.moves at hq
    split at hq <;> split at hq <;> simp only [List.mem_cons] at hq <;> grind
  obtain ⟨_,_,ou,ov,du,dv⟩ := g
  rcases options with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact .inl ⟨l,by omega,by omega,z⟩
  exact .inr ⟨l,by omega,by omega,z⟩

theorem half (g : Same u v) (h : Hit u v n) (four : ¬4 ∣ n) :
    (u ≤ n/2 ∧ Hit u v (n/2-u)) ∨ (v ≤ n/2 ∧ Hit u v (n/2-v)) := by
  obtain ⟨unit,even,z⟩ := h
  exact odd_cause g (by omega) (by omega)
    (quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(n/2) = n by omega]))

theorem fork (g : Same u v) (h : Hit u v n) (large : u+v ≤ n) :
    Hit u v (n-(u+v)) ∨
      (2*v ≤ n ∧ Hit u v (n-2*u) ∧ Hit u v (n-2*v)) := by
  have ⟨hu,lt,ou,ov,du,dv⟩ := g
  obtain ⟨unit,even,z⟩ := h
  have a := odd_cause g (by omega) (by omega) (sub_u_ne hu (by omega) z)
  have b := odd_cause g (by omega) (by omega) (sub_v_ne (by omega) (by omega) z)
  rw [show n-u-u = n-2*u by omega,show n-u-v = n-(u+v) by omega] at a
  rw [show n-v-u = n-(u+v) by omega,show n-v-v = n-2*v by omega] at b
  rcases a with ⟨_,p⟩|⟨_,p⟩
  · rcases b with ⟨_,q⟩|⟨_,q⟩
    · exact .inl q
    exact .inr ⟨by omega,p,q⟩
  exact .inl p

theorem midpoint (g : Same u v) (large : 2*v ≤ n)
    (l : Range u v (n-2*u)) (r : Range u v (n-2*v)) :
    Range u v n ∧ (n-2*v)%(u+v)+(v-u) = n%(u+v) := by
  obtain ⟨hu,hv,ou,ov,_,_⟩ := g
  let w := u+v
  let d := v-u
  let a := (n-2*u)%w
  let b := (n-2*v)%w
  change a < u ∧ 4 ∣ a at l
  change b < u ∧ 4 ∣ b at r
  have eq : a = (b+2*d)%w := by
    unfold a b w d
    rw [Nat.mod_add_mod,show n-2*v+2*(v-u) = n-2*u by omega]
  have diff : a = b+2*d := by
    by_cases e : b+2*d < w
    · exact eq.trans (Nat.mod_eq_of_lt e)
    rw [Nat.mod_eq_sub_mod (by omega : w ≤ b+2*d),
      Nat.mod_eq_of_lt (by unfold w d at *; omega)] at eq
    unfold w d at *
    omega
  have mid : b+d = n%w := by
    have e : (b+d)%w = n%w := by
      unfold b
      rw [Nat.mod_add_mod,show n-2*v+d = n-w by unfold d w; omega,
        ← Nat.mod_eq_sub_mod (by unfold w; omega)]
    exact (Nat.mod_eq_of_lt (show b+d < w by unfold w d at *; omega)).symm.trans e
  refine ⟨?_,mid⟩
  change n%w < u ∧ 4 ∣ n%w
  rw [← mid]
  unfold d at *
  omega

theorem support (g : Same u v) (h : Hit u v n) : Range u v n := by
  have ⟨hu,hv,ou,ov,du,dv⟩ := g
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases large : u+v ≤ n
    · rcases fork g h large with old|⟨l,p,q⟩
      · unfold Range
        rw [Nat.mod_eq_sub_mod large]
        exact ih _ (by omega) old
      exact (midpoint g l (ih _ (by omega) p) (ih _ (by omega) q)).1
    unfold Range
    rw [Nat.mod_eq_of_lt (by omega : n < u+v)]
    by_cases small : n < u
    · refine ⟨small,?_⟩
      by_cases four : 4 ∣ n
      · exact four
      have := half g h four
      omega
    have ⟨unit,even,z⟩ := h
    rcases odd_cause g (by omega) (by omega) (sub_u_ne hu (by omega) z) with
        ⟨lo,t⟩|⟨lo,_⟩
    · have p := ih _ (by omega) t
      unfold Range at p
      rw [Nat.mod_eq_of_lt (by omega : n-u-u < u+v)] at p
      have ⟨nd,_,prior⟩ := t
      have block : value u v (n/2-u) ≠ 0 :=
        quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(n/2-u) = n-u-u by omega])
      rcases half g h (by omega) with ⟨_,_,_,bad⟩|⟨_,_⟩
      · contradiction
      omega
    omega

end IMark.Long.ThirdResidues
