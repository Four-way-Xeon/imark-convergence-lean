import IMark.Research.OddOrderPointFull
import IMark.Research.OddOrderFour

/-!
# A converse for relatively prime reduced steps

If resets recur and a residue is eventually nonzero, its triple
is eventually zero. Each eventual zero class yields two eventual
nonzero classes. Thus the same two affine residue maps as in the
uniform obstruction act on the eventual zero classes. Transitivity
would force a heap and its triple to be zero simultaneously.
-/

namespace IMark.Long.OddOrder
open Tracks ThirdLayers
variable {A x y j B h r n p : Nat}

def Tail (A x y h r : Nat) (q : Prop) :=
  ∃ N, ∀ n, N ≤ n → n%6=3 → n%h=r%h → (Z A x y n ↔ q)

structure Repeats (A x y j B h : Nat) : Prop where
  pair : Pair A x y j
  prior : Prior A x y B
  sum : x+y=6*h
  unit : ¬3 ∣ h
  recurs : Recurring A x y

namespace Repeats
variable (b : Repeats A x y j B h)
include b

theorem cop : Nat.Coprime h 6 := by
  have := b.pair.facts
  have := b.sum
  exact Nat.Coprime.coprime_dvd_right (by decide : 6 ∣ 18)
    (ThirdAffine.coprime (by omega) b.unit)

private theorem phase (n i : Nat) : (n+i*(x+y))%h=n%h := by
  rw [b.sum,← Nat.mul_assoc,Nat.add_mul_mod_self_right]

private theorem force {q : Prop} {s : Nat} (late : B+3*y ≤ s)
    (clear : ∀ n, s ≤ n → n%6=3 → n%h=r%h →
      (q → ¬Z A x y (n/3)) ∧ (¬q → ¬Jump A x y n)) :
    Tail A x y h r q := by
  let P := fun n => n%h=r%h → (Z A x y n ↔ q)
  have := b.pair.facts
  have reach (n : Nat) (l : s ≤ n) (row : n%6=3) : ∃ i, P (n+i*(x+y)) := by
    obtain ⟨i,reset⟩ := b.recurs n row
    refine ⟨i,?_⟩
    intro eq
    have := b.pair.progress i
    have rr : (n+i*(x+y))%6=3 := by omega
    obtain ⟨no,stop⟩ := clear _ (by omega) rr eq
    rw [b.pair.true_row b.prior (by omega) rr]
    unfold Reset at reset
    grind
  have step (n : Nat) (l : s ≤ n) (row : n%6=3) (prev : P n) : P (n+(x+y)) := by
    intro eq
    have rr : (n+(x+y))%6=3 := by omega
    obtain ⟨no,stop⟩ := clear _ (by omega) rr eq
    have old := prev (by rw [b.sum,Nat.mul_comm,Nat.add_mul_mod_self_left] at eq;exact eq)
    rw [b.pair.true_row b.prior (by omega) rr,Nat.add_sub_cancel]
    grind
  exact eventually (P:=P) (m:=x+y) (d:=6) (by omega) (by omega) reach step

theorem triple (low : Tail A x y h r False) : Tail A x y h (3*r) True := by
  obtain ⟨N,low⟩ := low
  apply b.force (s := 3*N+3*B+3*y) (by omega)
  intro n l row same
  refine ⟨?_,fun bad => (bad trivial).elim⟩
  intro _
  by_cases d : 3 ∣ n/3
  · have e : (n/3)%h=r%h := by
      apply Bound.cancel (a := 0) (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) b.cop)
      rwa [Nat.add_zero,Nat.add_zero,show 3*(n/3)=n by omega]
    exact (low _ (by omega) (by omega) e).mp
  exact b.pair.no_unit b.prior (by omega) (by omega) d

theorem double (high : Tail A x y h r True) (choice : p=x ∨ p=y) :
    Tail A x y h (2*r+3*p) False := by
  obtain ⟨N,high⟩ := high
  apply b.force (s := 2*N+2*B+3*y) (by omega)
  intro n l row same
  refine ⟨fun f => f.elim,?_⟩
  intro _
  have := b.pair.facts
  by_cases d : 2 ∣ (n-x)/2
  · have eq : 2*((n-p)/2-p)+3*p=n := by omega
    have e : ((n-p)/2-p)%h=r%h := by
      apply Bound.cancel (a := 3*p) (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) b.cop)
      rwa [eq]
    have z := (high _ (by omega) (by omega) e).mpr trivial
    intro hit
    have w : Z A x y ((n-p)/2) := by
      rcases choice with rfl|rfl
      · exact hit.1
      exact hit.2
    exact b.pair.avoids choice (by omega) w z
  exact b.pair.no_repeat b.prior (by omega) row d

theorem six (high : Tail A x y h r True) (choice : p=x ∨ p=y) :
    Tail A x y h (6*r+9*p) True := by
  have t := b.triple (b.double high choice)
  rwa [show 3*(2*r+3*p)=6*r+9*p by omega] at t

theorem no_high (co : Nat.Coprime x y) : ¬Tail A x y h r True := by
  intro hit
  let P := fun r => Tail A x y h r True
  have := b.pair.facts
  have := b.sum
  have res (i k : Nat) (e : i%h=k%h) (hi : P i) : P k := by
    obtain ⟨N,z⟩ := hi
    exact ⟨N,fun n l row same => z n l row (same.trans e.symm)⟩
  have all : ∀ r, P r := Bound.invariant (by omega) b.sum b.cop co res
    (fun _ k => b.six k (.inl rfl)) (fun _ k => b.six k (.inr rfl)) hit
  obtain ⟨M,h₁⟩ := all 3
  obtain ⟨N,h₃⟩ := all 9
  let i := M+N
  let n := 3+i*(x+y)
  have big := Nat.le_mul_of_pos_right i (show 0<x+y by omega)
  have := b.pair.progress i
  have l : M+N ≤ n := by unfold n i at *;omega
  have row : n%6=3 := by unfold n;omega
  have z := (h₁ n (by omega) row (b.phase 3 i)).mpr trivial
  have y' : (3*n)%h=9%h := by
    unfold n
    rw [Nat.mul_add,← Nat.mul_assoc 3 i]
    exact b.phase 9 (3*i)
  have z' := (h₃ _ (by omega) (by omega) y').mpr trivial
  exact quotient_ne (.inr rfl) (Nat.mul_pos b.pair.size (show 0<n by omega))
    (by unfold Z at z'; rwa [Nat.mul_left_comm A 3] at z') z

theorem live (co : Nat.Coprime x y) : Live A x y := by
  intro r row
  apply Classical.byContradiction
  intro fail
  apply b.no_high (r:=3*r) co
  apply b.triple
  refine ⟨r,?_⟩
  intro n l odd same
  have dh : h ∣ n-r := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
  have dm : x+y ∣ n-r := by
    rw [b.sum,Nat.mul_comm]
    exact b.cop.mul_dvd_of_dvd_of_dvd dh (by omega)
  obtain ⟨i,e⟩ := dm
  rw [Nat.mul_comm] at e
  exact iff_false_intro fun z => fail ⟨i,by rwa [show r+i*(x+y)=n by omega]⟩

end Repeats
end IMark.Long.OddOrder
