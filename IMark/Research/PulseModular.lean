import IMark.Research.PulseModularModel
import IMark.Research.PulseModularBook12
import IMark.Research.PulseModularBook13
import IMark.Research.PulseModularBook22
import IMark.Research.PulseModularBook23

/-!
# Opening matches detect divisibility at the base of a smooth rectangle

The four certificates rule out four families of starts. Multiplication
by bounded powers of two and three puts every start of insufficient
valuation in one of those families. The sample numbers start at one.
No convergence or recurrence is assumed.
-/

namespace IMark.Long.Pulse.Modular

open ScaleChange (Rare)

variable {u n m a b c d i j p v N δ : Nat}

theorem blocked12 (k : Nat) : ¬ Match 1 (origin 3888 k) 3 3 :=
  exclude (.inl rfl) Book12.impossible k

theorem blocked22 (k : Nat) : ¬ Match 2 (origin 1944 k) 3 3 :=
  exclude (.inr rfl) Book22.impossible k

theorem blocked3 (g : u = 1 ∨ u = 2) (k : Nat) : ¬ Match u (origin 1440 k) 3 3 := by
  rcases g with rfl|rfl
  · exact exclude (.inl rfl) Book13.impossible k
  exact exclude (.inr rfl) Book23.impossible k

theorem Match.restrict (h : Match u n a b) (hc : c ≤ a) (hd : d ≤ b) :
    Match u n c d :=
  fun i j hi hj => h i j (Nat.le_trans hi hc) (Nat.le_trans hj hd)

theorem Match.translate (h : Match u n a b) (hi : i+3 ≤ a) (hj : j+3 ≤ b) :
    Match u (2^i*3^j*n) 3 3 := by
  intro k l hk hl q lo top
  rw [show 2^k*3^l*(2^i*3^j*n) = 2^(i+k)*3^(j+l)*n by
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl]
  exact h _ _ (by omega) (by omega) _ lo top

/-- A finite check on a residue r mod m. The final condition
makes the same multiplier work on the entire residue class. -/
private def fits (m δ r i j : Nat) : Prop :=
  let x := 2^i*3^j
  x*r%7776 = δ ∧ origin δ 0 ≤ x*r ∧ 7776 ∣ x*m

private instance (m δ r i j : Nat) : Decidable (fits m δ r i j) := by
  unfold fits
  infer_instance

private theorem lift (h : fits m δ (n%m) i j) :
    ∃ k, 2^i*3^j*n = origin δ k := by
  let x := 2^i*3^j
  let r := n%m
  obtain ⟨res,lo,s,hs⟩ := h
  change x*r%7776 = δ at res
  change origin δ 0 ≤ x*r at lo
  change x*m = 7776*s at hs
  have remainder := Nat.mod_add_div (x*r) 7776
  have total : x*n = 7776*(x*r/7776+s*(n/m))+δ := by
    have eq : n = r+m*(n/m) := (Nat.mod_add_div n m).symm
    conv => lhs; rw [eq]
    rw [Nat.mul_add,← Nat.mul_assoc x m,hs,Nat.mul_assoc 7776,Nat.mul_add 7776]
    omega
  unfold origin at lo
  refine ⟨x*r/7776+s*(n/m)-10,?_⟩
  change x*n = _
  unfold origin
  omega

private theorem rotate12 : ∀ r : Fin 32, ¬ 32 ∣ r.val →
    ∃ i : Fin 5, fits 32 3888 r.val i.val 8 := by decide +kernel

private theorem rotate22 : ∀ r : Fin 32, ¬ 8 ∣ r.val →
    ∃ i : Fin 4, ∃ j : Fin 2, fits 32 1944 r.val i.val (j.val+9) := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem rotate3 : ∀ r : Fin 243, ¬ 27 ∣ r.val →
    ∃ i : Fin 18, ∃ j : Fin 3, fits 243 1440 r.val (i.val+14) j.val := by decide +kernel

theorem binary14 (h : Match 1 n 7 11) : 32 ∣ n := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨i,hi⟩ := rotate12 ⟨n%32,by omega⟩ (show ¬ 32 ∣ n%32 by omega)
  obtain ⟨k,eq⟩ := lift (n := n) (m := 32) hi
  exact blocked12 k (eq ▸ h.translate (i := i.val) (j := 8) (by omega) (by decide))

theorem binary23 (h : Match 2 n 6 13) : 8 ∣ n := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨i,j,hi⟩ := rotate22 ⟨n%32,by omega⟩ (show ¬ 8 ∣ n%32 by omega)
  obtain ⟨k,eq⟩ := lift (n := n) (m := 32) hi
  exact blocked22 k (eq ▸ h.translate (i := i.val) (j := j.val+9) (by omega) (by omega))

theorem ternary (g : u = 1 ∨ u = 2) (h : Match u n 34 5) : 27 ∣ n := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨i,j,hi⟩ := rotate3 ⟨n%243,by omega⟩ (show ¬ 27 ∣ n%243 by omega)
  obtain ⟨k,eq⟩ := lift (n := n) (m := 243) hi
  exact blocked3 g k (eq ▸ h.translate (i := i.val+14) (j := j.val) (by omega) (by omega))

def factor (u : Nat) := if u = 1 then 864 else 216

theorem divisor (g : u = 1 ∨ u = 2) (h : Match u n 34 13) : factor u ∣ n := by
  have tri := ternary g (h.restrict (by decide) (by decide))
  rcases g with rfl|rfl
  · have bin := binary14 (h.restrict (by decide) (by decide))
    change 864 ∣ n
    omega
  have bin := binary23 (h.restrict (by decide) (by decide))
  change 216 ∣ n
  omega

/-- A nondivisible start has a concrete mismatch among these samples. -/
theorem mismatch (g : u = 1 ∨ u = 2) (h : ¬ factor u ∣ n) :
    ∃ i j q, i ≤ 34 ∧ j ≤ 13 ∧ 1 ≤ q ∧ q ≤ 21 ∧
      ¬ (Rare u q ↔ Rare u (2^i*3^j*n+q)) := by
  apply Classical.byContradiction
  intro none
  apply h
  apply divisor g
  intro i j hi hj q lo top
  exact Classical.byContradiction fun bad => none ⟨i,j,q,hi,hj,lo,top,bad⟩

theorem pure_match (h : Pure u p) (hp : 0 < p) (a b : Nat) : Match u p a b := by
  have tail : Tail u p 1 := ⟨hp,h⟩
  intro i j _ _ q lo _
  rw [Nat.add_comm _ q]
  exact tail.repeat lo (Nat.dvd_mul_left _ _)

theorem pure_divisor (g : u = 1 ∨ u = 2) (h : Pure u p) : factor u ∣ p := by
  by_cases hp : 0 < p
  · exact divisor g (pure_match h hp _ _)
  rw [show p = 0 by omega]
  exact Nat.dvd_zero _

/-- For a tail with any positive sample, the very same period works
from sample one and obeys the same divisibility restriction. -/
theorem tail_divisor (g : Rank.Star u v) (h : Tail u p N)
    (hn : N ≤ n) (hit : Rare u n) : Pure u p ∧ factor u ∣ p := by
  have pure := ((h.dichotomy g).resolve_right (fun dry => dry.2.1 _ hn hit)).2.1
  exact ⟨pure,pure_divisor (by unfold Rank.Star at g; omega) pure⟩

theorem empty_of_period (g : Rank.Star u v) (h : Tail u p N) (miss : ¬ factor u ∣ p) :
    ¬ Rank.Pointwise u v ∧ (∀ n, N ≤ n → ¬ Rare u n) ∧ DryLine u (stride p N) := by
  exact (h.dichotomy g).resolve_left fun pw =>
    miss (pure_divisor (by unfold Rank.Star at g; omega) pw.2.1)

end IMark.Long.Pulse.Modular
