import IMark.Research.PulseSparseTail

/-!
# The exact sparse tail in the unbounded case

An ordinary block translates the probe to a residue test. Both
possible offsets in the probe have the same residue modulo five.
Four blocks at x, 2x, 3x and 4x remove the unknown translation.
Consequently the product of observation step and period must be
divisible by five in the unbounded branch.
-/

namespace IMark.Long.Pulse

open Rank GrowthSquare
open OffsetGrid (Unbounded)
open SmoothDrop (Seen)
open ScaleChange (offset)

variable {u v D p N n x a r : Nat}

/-- In the unbounded branch the residue is taken on the raw index. -/
def Phase (u x : Nat) :=
  if u = 1 then x%5 = 2 ∨ x%5 = 4 else x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3

private def active (u r : Nat) :=
  if u = 1 then r = 1 ∨ r = 4 else ¬ (r = 2 ∨ r = 3)

private theorem SparseTail.read (h : SparseTail u D p N) (g : Star u v)
    (lo : N ≤ n) (big : 3 ≤ D*n) (later : 6*(D*n)-offset u ≤ x)
    (o : Ordinary u v (30*(D*p)+90) x) :
    Probe u (D*n) ↔ active u ((6*(D*n)-offset u+5-x%5)%5) := by
  let z := 6*(D*n)-offset u
  let m := 30*(D*p)
  let k := (x-z)/m+1
  let q := n+p*(5*k)
  let t := z+m*k-x
  have pos : 0 < m := Nat.mul_pos (by decide) (Nat.mul_pos h.step h.pos)
  have range : x < z+m*k ∧ z+m*k ≤ x+m := by
    have eq := Nat.mod_add_div (x-z) m
    have rem := Nat.mod_lt (x-z) pos
    unfold k
    rw [Nat.mul_succ]
    change z ≤ x at later
    omega
  have residue : (6*(D*n)-offset u+5-x%5)%5 = t%5 := by
    change (z+5-x%5)%5 = t%5
    have five : 5 ∣ m*k := Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_right_of_dvd (by decide : 5 ∣ 30) _) _
    unfold t
    omega
  have spread : 6*(D*q) = 6*(D*n)+m*k := by
    unfold q m
    rw [Nat.mul_add D,Nat.mul_add 6]
    congr 1
    rw [show 30 = 6*5 by decide]
    ac_rfl
  have base : 6*(D*q)-offset u = x+t := by
    have := g.pos.1
    unfold t z offset at *
    omega
  have see (j : Nat) (hj : j ≤ 3) :
      Seen u (D*q+5*j) ↔ active u (t%5) := by
    have size : t+30*j ≤ 30*(D*p)+90 := by
      change t+30*j ≤ m+90
      unfold t
      omega
    have eq : 6*(D*q+5*j)-offset u = x+(t+30*j) := by
      have := g.pos.1
      unfold offset at *
      omega
    have law := o _ size
    rw [show (t+30*j)%5 = t%5 by omega] at law
    unfold Seen active
    rw [eq]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact law
    exact not_congr law
  have s := see 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero] at s
  rw [residue,h.shift lo (5*k)]
  change Probe u (D*q) ↔ _
  rw [Probe,SmoothDrop.step,s,see (3-u) (by omega)]
  exact ⟨fun e => e.elim id And.left,Or.inl⟩

private theorem aligned (g : Star u v) {P : Prop}
    (one : P ↔ active u ((a+5-x%5)%5))
    (two : P ↔ active u ((a+5-(2*x)%5)%5))
    (three : P ↔ active u ((a+5-(3*x)%5)%5))
    (four : P ↔ active u ((a+5-(4*x)%5)%5)) : P ↔ active u (a%5) := by
  have cast (c : Nat) : c*x%5 = (c*(x%5))%5 := by
    rw [Nat.mul_mod c x,Nat.mul_mod c (x%5),Nat.mod_mod]
  rw [cast] at two three four
  have zero : x%5 = 0 := by
    by_cases h : x%5 = 0
    · exact h
    rcases (by omega : x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4) with e|e|e|e <;>
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      by_cases b : P <;> simp [b,active,e] at one two three four <;> omega
  rwa [zero,Nat.sub_zero,show (a+5)%5 = a%5 by omega] at one

theorem SparseTail.ordinary (h : SparseTail u D p N) (g : Star u v)
    (high : Unbounded u v) (lo : N ≤ n) (big : 3 ≤ D*n) :
    Probe u (D*n) ↔ Phase u (D*n) := by
  obtain ⟨x,large,sq⟩ := ordinary_square g high 2 (30*(D*p)+90) (6*(D*n)-offset u)
  have one : Ordinary u v (30*(D*p)+90) x := by
    simpa [place] using sq 0 0 (by decide) (by decide)
  have two : Ordinary u v (30*(D*p)+90) (2*x) := sq 1 0 (by decide) (by decide)
  have three : Ordinary u v (30*(D*p)+90) (3*x) := sq 0 1 (by decide) (by decide)
  have four : Ordinary u v (30*(D*p)+90) (4*x) := sq 2 0 (by decide) (by decide)
  apply (aligned g (h.read g lo big (by omega) one) (h.read g lo big (by omega) two)
    (h.read g lo big (by omega) three) (h.read g lo big (by omega) four)).trans
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [active,Phase,offset] <;> omega

private theorem period_five (g : Star u v)
    (same : ∀ k, Phase u a ↔ Phase u (a+r*k)) : 5 ∣ r := by
  have table : ∀ x y : Fin 5, (∀ k : Fin 5, Phase u x.val ↔
      Phase u (x.val+y.val*k.val)) → y.val = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Phase <;> decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  apply table ⟨a%5,by omega⟩ ⟨r%5,by omega⟩
  intro k
  have eq : (a+r*k.val)%5 = (a%5+r%5*k.val)%5 := by
    calc
      _ = (a%5+(r%5*(k.val%5))%5)%5 := by rw [Nat.add_mod,Nat.mul_mod]
      _ = _ := by
        symm
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,Nat.mod_mod]
  have hold := same k.val
  change Phase u (a%5) ↔ Phase u (a%5+r%5*k.val)
  unfold Phase at hold ⊢
  rw [eq] at hold
  rwa [Nat.mod_mod]

theorem SparseTail.five (h : SparseTail u D p N) (g : Star u v) (high : Unbounded u v) :
    5 ∣ D*p := by
  have big : 3 ≤ D*(N+3) := Nat.le_trans (by omega : 3 ≤ N+3)
    (Nat.le_mul_of_pos_left _ h.step)
  apply period_five (a := D*(N+3)) g
  intro k
  have eq : D*(N+3+p*k) = D*(N+3)+D*p*k := by rw [Nat.mul_add D (N+3),Nat.mul_assoc D p]
  rw [← eq,← h.ordinary g high (by omega) big,← h.ordinary g high (by omega) (by omega)]
  exact h.shift (by omega) _

theorem SparseTail.coprime (h : SparseTail u D p N) (g : Star u v) (div : ¬ 5 ∣ D*p) :
    ∃ c, PaperBound u v c :=
  (h.decision g).mpr (fun high => div (h.five g high))

theorem SparseTail.alternative (h : SparseTail u D p N) (g : Star u v) :
    ((∃ c, PaperBound u v c) ∧
      ∀ n, 3 ≤ D*n → (Probe u (D*n) ↔ Probe u (D*(n+p)))) ∨
    (Unbounded u v ∧ (¬ ∃ c, PaperBound u v c) ∧ 5 ∣ D*p ∧
      ∀ n, N ≤ n → 3 ≤ D*n → (Probe u (D*n) ↔ Phase u (D*n))) := by
  by_cases high : Unbounded u v
  · exact Or.inr ⟨high,(GrowthWeight.unbounded_consequences g high).1,h.five g high,
      fun _ lo big => h.ordinary g high lo big⟩
  have b := (h.decision g).mpr high
  exact Or.inl ⟨b,fun _ large => h.remove_cutoff g b large⟩

end IMark.Long.Pulse
