import IMark.Research.RayPointwiseGame
import IMark.Research.ComplexityAutomatic

/-!
# The step-five pairs with a single divisor congruent to one modulo five

The four cases are (1,4) at 6, (1,4) at 11+5k, (2,3) at 6 and
(2,3) at 11+5k. These variants have only the indicated single divisor.
The two games with divisors 2 and 3 are separate questions.

Each digit row has six entries for divisor 6, or eleven entries and
a repeating group of five. Entries are packed little-endian in five
bits, and the output values take two bits.
-/

namespace IMark.Driven.Fifth

abbrev Kind := Fin 4
abbrev Letter := Fin 20

def small (t : Kind) := decide (t.val%2=0)
def u (t : Kind) := if t.val<2 then 1 else 2
def v (t : Kind) := 5-u t
def d (t : Kind) (k : Nat) := if small t then 6 else 11+5*k

theorem bounds (t : Kind) : 1 ≤ u t ∧ u t < v t ∧ v t ≤ 4 := by
  have all : ∀ z : Kind, 1 ≤ u z ∧ u z < v z ∧ v z ≤ 4 := by decide
  exact all t

theorem large (t : Kind) (k : Nat) : 6 ≤ d t k := by unfold d;split <;> omega

def game (t : Kind) (k : Nat) : Rules :=
  ⟨[v t,u t],[d t k],v t,by have := bounds t;omega,by simp,
    by have := bounds t;simp;omega,by have := large t k;simp;omega⟩

private def rows : Vector (Vector Nat 20) 4 := #v[
  #v[0x41cc51a0e628c4418820,0x1a0e628d0731468398a9,0x398a341cc51a0e628c44,0x41cc51a0e628d0731468,
     0x1a0e628d0731468398a3,0x1a0e628d0731468398a3,0x28d0731468398a341cc5,0x31468398a341cc51a0e6,
     0x398a341cc51a0e628d07,0x41cc51a0e628d0731468,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,
     0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,
     0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9],
  #v[0x41cc51a0e628c4418820,0x1a0e628d0731468398a9,0x398a341cc51a0e628c44,0x41cc51a0e628d0731468,
     0x1a0e628d0731468398a3,0x1a0e628d0731468398a3,0x28d0731468398a341cc5,0x31468398a341cc51a0e6,
     0x398a341cc51a0e628d07,0x41cc51a0e628d0731468,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,
     0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,
     0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9,0x1a0e628d0731468398a9],
  #v[0xa418820,0x12829c66,0x1a94316a,0x1e71a18e,
     0x20f3ca30,0x12829e53,0x1a94316d,0x20f3ca30,
     0x1a94316d,0x16d4a18b,0x18b6a50c,0x10c5b528,
     0x12862da9,0x18b6a50c,0x10c5b528,0x23079e51,
     0x25183cf2,0xf28c1e7,0x1e79460f,0xf28c1e7],
  #v[0x41cca4a0e61942418820,0x615ee6b0af735850994b,0x6b0af735857b9ac2bdd0,0x3994941cca4a0e6195f1,
     0x41cca4a0e65250732928,0x6b0af735857b9ac2bdcd,0x41cca4a0e65250732928,0x4a0e6525073292839949,
     0x52507329283994941cca,0x329283994941cca4a0e6,0x3994941cca4a0e652507,0x329283994941cca4a0e6,
     0x735857b9ac2bdcd615ee,0x7b9ac2bdcd615ee6b0af,0x2bdcd615ee6b0af73585,0x615ee6b0af735857b9ac,
     0x7b9ac2bdcd615ee6b0af,0x2bdcd615ee6b0af73585,0x615ee6b0af735850994b,0x615ee6b0af735850994b]]

private def valueData : Vector Nat 4 :=
  #v[0x5555589244,
    0x5555589244,
    0xd0b4687250,
    0xe16d09250]

def slot (j : Nat) := if j < 11 then j else 11+(j-11)%5

private def rawChild (t : Kind) (s : Letter) (j : Nat) : Letter :=
  ⟨((((rows.get t).get s)  >>> (5*j))%32)%20,Nat.mod_lt _ (by decide)⟩

def child (t : Kind) (s : Letter) (j : Nat) := rawChild t s (slot j)

def out (t : Kind) (s : Letter) := ((valueData.get t) >>> (2*s.val))%4

variable {t : Kind} {k n i : Nat}

theorem child_add (t : Kind) (s : Letter) (hi : 11 ≤ i) :
    child t s (i+5) = child t s i := by
  have e : slot (i+5) = slot i := by unfold slot;split <;> split <;> omega
  unfold child
  rw [e]

def letter (t : Kind) (k n : Nat) : Letter :=
  if n=0 then 0 else child t (letter t k (n/d t k)) (n%d t k)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by have := large t k;omega)

theorem zero (t : Kind) (k : Nat) : letter t k 0=0 := by rw [letter,ite_eq_left rfl]

theorem at_digit (n : Nat) (hi : i < d t k) :
    letter t k (d t k*n+i) = child t (letter t k n) i := by
  have pos : 0 < d t k := by have := large t k;omega
  by_cases e : d t k*n+i=0
  · have := Nat.le_mul_of_pos_left n pos
    rw [e,show n=0 by omega,show i=0 by omega,zero]
    have a : ∀ tag : Kind, child tag 0 0=0 := by decide +kernel
    exact (a t).symm
  have div : (d t k*n+i)/d t k = n := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,Nat.zero_add]
  have rem : (d t k*n+i)%d t k=i := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  rw [letter,ite_eq_right e,div,rem]

private def edges : Vector (Vector Nat 20) 4 := #v[
  #v[0x2,0x4,0x208,0x30,
     0x4,0x40,0x80,0x100,
     0x8,0x20,0,0,
     0,0,0,0,
     0,0,0,0],
  #v[0x2,0x4,0x8,0x30,
     0x4,0x40,0x80,0x100,
     0x208,0x20,0,0,
     0,0,0,0,
     0,0,0,0],
  #v[0x2,0x4,0x8,0x90,
     0x20,0x140,0x8,0x8020,
     0x208,0x2400,0x800,0x1000,
     0x100,0x4800,0x1000,0x10000,
     0xa0000,0x40000,0x80,0x40000],
  #v[0x2,0x24,0x8,0x50,
     0x2,0x1008,0x82,0x100,
     0xa00,0x400,0x40,0x400,
     0x12000,0x24000,0x8000,0x20,
     0x4000,0x8000,0,0]]

def adjacent (t : Kind) (s r : Letter) := ((edges.get t).get s).testBit r.val

private theorem internal : ∀ t : Kind, ∀ s : Letter, ∀ j : Fin 16,
    (small t=true → j.val<5) → adjacent t (child t s j.val) (child t s (j.val+1))=true :=
  by decide +kernel

private theorem across : ∀ t : Kind, ∀ s r : Letter, adjacent t s r=true →
    (small t=true → adjacent t (child t s 5) (child t r 0)=true) ∧
    (small t=false → adjacent t (child t s 10) (child t r 0)=true ∧
      adjacent t (child t s 15) (child t r 0)=true) := by decide +kernel

private theorem inside (s : Letter) (hi : i+1 < d t k) :
    adjacent t (child t s i) (child t s (i+1))=true := by
  have size : slot i < 16 := by unfold slot;split <;> omega
  have same : slot (slot i)=slot i := by unfold slot;split <;> (try split) <;> omega
  have next : slot (slot i+1)=slot (i+1) := by
    unfold slot;split <;> split <;> (try split) <;> omega
  have h := internal t s ⟨_,size⟩ (fun e => by
    rw [d,ite_eq_left e] at hi
    change slot i < 5
    unfold slot;split <;> omega)
  simp only [child,same,next] at h
  exact h

private theorem boundary {s r : Letter} (a : adjacent t s r=true) (last : i+1=d t k) :
    adjacent t (child t s i) (child t r 0)=true := by
  have b := across t s r a
  cases e : small t with
  | true =>
    rw [d,ite_eq_left e] at last
    rw [show i=5 by omega]
    exact b.1 e
  | false =>
    rw [d,ite_eq_right (by simp [e])] at last
    by_cases tiny : k=0
    · rw [show i=10 by omega];exact (b.2 e).1
    have m : slot i = slot 15 := by unfold slot;split <;> split <;> omega
    unfold child
    rw [m]
    exact (b.2 e).2

theorem links (t : Kind) (k n : Nat) :
    adjacent t (letter t k n) (letter t k (n+1))=true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let q := n/d t k
    let r := n%d t k
    have h := large t k
    have hi : r < d t k := Nat.mod_lt _ (by omega)
    have e : d t k*q+r=n := Nat.div_add_mod _ _
    have a : letter t k n=child t (letter t k q) r := e ▸ at_digit q hi
    rw [a]
    by_cases last : r+1=d t k
    · have lt : q < n := by have := Nat.le_mul_of_pos_left q (by omega : 0 < d t k);omega
      rw [show n+1=d t k*(q+1)+0 by rw [Nat.mul_succ];omega,at_digit _ (by omega)]
      exact boundary (ih q lt) last
    rw [show n+1=d t k*q+(r+1) by omega,at_digit q (by omega)]
    exact inside _ (by omega : r+1 < d t k)

theorem positive (hn : 0 < n) : letter t k n ≠ 0 := by
  have no : ∀ tag : Kind, ∀ s : Letter, adjacent tag s 0=false := by decide +kernel
  cases n with
  | zero => omega
  | succ n =>
    intro e
    have h := links t k n
    rw [e,no] at h
    contradiction

end IMark.Driven.Fifth
