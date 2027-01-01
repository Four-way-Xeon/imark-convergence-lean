import IMark.Research.RayPointwiseGame

/-!
# A twelve-state description of the single-divisor family

The game has subtraction set {1,2} and divisor d=4+3k. Its true
Grundy sequence was determined in Friman and Nivasch, Some i-Mark games,
Theorem 1. We verify an equivalent digit form directly from the game
equation. Adjacent letters predict compatible memory pairs on the next
larger scale.
-/

namespace IMark.Driven.OneModThree

def d (k : Nat) := 4+3*k

theorem large (k : Nat) : 4 ≤ d k := by unfold d;omega

def game (k : Nat) : Rules :=
  ⟨[2,1],[d k],2,by decide,by decide,by decide,by simp [d];omega⟩

abbrev Letter := Fin 12

/-- Every row consists of four digits followed by repetitions of three.
Labels 0,1,2,3 denote the initial four positions. Labels 4 to 6 and
7 to 9 record the two periodic words. Labels 10,11 mark their ends. -/
def data : Vector (Vector Letter 7) 12 := #v[
    #v[0,1,2,3,5,6,4],
    #v[10,1,8,9,7,8,9],
    #v[7,8,9,7,8,9,7],
    #v[11,3,5,6,4,5,6],
    #v[6,4,5,6,4,5,6],
    #v[4,5,6,4,5,6,4],
    #v[5,6,4,5,6,4,5],
    #v[9,7,8,9,7,8,9],
    #v[7,8,9,7,8,9,7],
    #v[8,9,7,8,9,7,8],
    #v[4,5,6,4,5,6,4],
    #v[7,8,9,7,8,9,7]]

def slot (i : Nat) : Fin 7 := ⟨if i<4 then i else 4+(i-4)%3,by split <;> omega⟩
def child (s : Letter) (i : Nat) := (data.get s).get (slot i)
def out (s : Letter) : Nat := (#v[0,1,2,0,0,1,2,1,0,2,3,3]).get s

variable {k n i : Nat}

theorem child_add (s : Letter) (h : 4 ≤ i) : child s (i+3) = child s i := by
  have e : slot (i+3) = slot i := by
    apply Fin.ext
    simp only [slot]
    split <;> split <;> omega
  unfold child
  rw [e]

def letter (k n : Nat) : Letter :=
  if n=0 then 0 else child (letter k (n/d k)) (n%d k)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by have := large k;omega)

theorem zero (k : Nat) : letter k 0=0 := by rw [letter,ite_eq_left rfl]

theorem at_digit (n : Nat) (hi : i < d k) :
    letter k (d k*n+i) = child (letter k n) i := by
  have pos : 0 < d k := by have := large k;omega
  by_cases e : d k*n+i=0
  · have := Nat.le_mul_of_pos_left n pos
    rw [e,show n=0 by omega,show i=0 by omega,zero]
    rfl
  have div : (d k*n+i)/d k = n := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,Nat.zero_add]
  have rem : (d k*n+i)%d k=i := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  rw [letter,ite_eq_right e,div,rem]

private theorem positive_digit : ∀ s : Letter, ∀ j : Fin 7,
    0 < s.val+j.val → child s j.val ≠ 0 := by decide +kernel

theorem positive (hn : 0 < n) : letter k n ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := large k
    have pos : 0 < (letter k (n/d k)).val + (slot (n%d k)).val := by
      by_cases little : n/d k=0
      · have small : n < d k := (Nat.div_eq_zero_iff.mp little).resolve_left (by omega)
        rw [Nat.mod_eq_of_lt small]
        simp only [slot]
        split <;> omega
      have a := ih (n/d k) (Nat.div_lt_self hn (by omega)) (Nat.pos_of_ne_zero little)
      have : 0 < (letter k (n/d k)).val := Nat.pos_of_ne_zero (fun e => a (Fin.ext e))
      omega
    rw [letter,ite_eq_right (by omega)]
    have clean : ∀ j : Fin 7, slot j.val = j := by decide +kernel
    have t := positive_digit _ _ pos
    unfold child at t
    rwa [clean] at t

/-- The values immediately before and after a full block, packed in
base four with the older entry first. The initial block is special. -/
def before (s : Letter) : Nat := (#v[0,8,2,9,1,6,8,4,2,9,6,2]).get s

def finish (s : Letter) : Nat :=
  4*out (child s 2)+out (child s 3)

private theorem internal : ∀ s : Letter, ∀ j : Fin 7,
    finish (child s j.val)=before (child s (j.val+1)) := by decide +kernel

private theorem edge : ∀ s t : Letter, t ≠ 0 → finish s = before t →
    finish (child s 3)=before (child t 0) ∧
    finish (child s 6)=before (child t 0) := by decide +kernel

private theorem inside (s : Letter) (i : Nat) :
    finish (child s i) = before (child s (i+1)) := by
  have nxt : slot ((slot i).val+1) = slot (i+1) := by
    apply Fin.ext
    simp only [slot]
    split <;> split <;> (try split) <;> omega
  have clean : ∀ j : Fin 7, slot j.val = j := by decide +kernel
  have t := internal s (slot i)
  unfold child at t
  rwa [clean,nxt] at t

theorem adjacent (k n : Nat) : finish (letter k n) = before (letter k (n+1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let q := n/d k
    let r := n%d k
    have h := large k
    have small : r < d k := Nat.mod_lt _ (by omega)
    have e : n = d k*q+r := (Nat.div_add_mod _ _).symm
    by_cases last : r+1=d k
    · have lt : q < n := by
        have := Nat.le_mul_of_pos_left q (by omega : 0 < d k)
        omega
      have a := edge _ _ (positive (Nat.succ_pos q)) (ih q lt)
      have e' : n+1 = d k*(q+1)+0 := by rw [Nat.mul_succ];omega
      have t : letter k n = child (letter k q) r := e ▸ at_digit q small
      rw [t,e',at_digit _ (by omega)]
      have rem : slot r = slot 3 ∨ slot r = slot 6 := by
        unfold d at last
        by_cases little : k=0
        · left;rw [show r=3 by omega]
        right
        apply Fin.ext
        simp only [slot]
        split <;> split <;> omega
      rcases rem with m|m
      · unfold child;rw [m];exact a.1
      unfold child;rw [m];exact a.2
    have t : letter k n = child (letter k q) r := e ▸ at_digit q small
    rw [t,show n+1=d k*q+(r+1) by omega,at_digit q (by omega)]
    exact inside _ _

end IMark.Driven.OneModThree
