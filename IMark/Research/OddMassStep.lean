import IMark.Research.OddMassData

/-!
# A contracting weight for odd centres

The local inequality compares three consecutive odd centres separated
by ten with a single odd centre on the third row. A boundary term
depends only on one block and the clock modulo twelve. It disappears
at every internal cut when neighbouring inequalities are added.
-/

namespace IMark.Long.OddMass

private def fee (clock : Nat) (present next : Bool) : Nat :=
  match clock,present,next with
  | 1,true,false => 73
  | 1,true,true => 127
  | 3,true,false => 135
  | 3,true,true => 1
  | 5,true,false => 37
  | 5,true,true => 57
  | 7,true,true => 125
  | 9,true,false => 119
  | 9,true,true => 1
  | 11,true,false => 64
  | 11,true,true => 1
  | _,true,_ => 1
  | _,false,_ => 0

private def potential (clock : Nat) (X : Block) : Nat :=
  match clock,X.a,X.b,X.c,X.y with
  | 1,false,false,false,false => 16300
  | 1,false,false,false,true => 38062
  | 1,false,false,true,true => 38062
  | 1,false,true,false,true => 38062
  | 1,false,true,true,true => 38062
  | 3,false,false,false,false => 16300
  | 3,false,false,false,true => 22700
  | 3,false,false,true,false => 16300
  | 3,false,false,true,true => 22700
  | 3,false,true,true,true => 22082
  | 3,true,true,true,false => 21762
  | 5,false,false,false,false => 16300
  | 5,false,false,false,true => 20025
  | 5,false,false,true,false => 16300
  | 5,false,false,true,true => 20025
  | 5,false,true,false,true => 20025
  | 5,false,true,true,true => 20025
  | 7,false,false,false,false => 16300
  | 7,false,false,false,true => 41391
  | 7,false,false,true,false => 16300
  | 7,false,false,true,true => 41391
  | 7,false,true,true,true => 41200
  | 9,false,false,false,false => 16300
  | 9,false,false,false,true => 35090
  | 9,false,false,true,false => 16300
  | 9,false,false,true,true => 35090
  | 9,false,true,false,true => 22590
  | 9,false,true,true,true => 22590
  | 9,true,false,false,false => 53
  | 9,true,true,true,false => 22000
  | 11,false,false,false,false => 16300
  | 11,false,false,false,true => 19189
  | 11,false,false,true,false => 16300
  | 11,false,false,true,true => 19189
  | 11,false,true,true,true => 19189
  | _,_,_,_,_ => 0

/-- An odd centre contributes between one and 135 when it is a zero,
and zero otherwise. The definition also evaluates at other heaps. -/
def weight (m : Nat) := fee (m%12) (zero m) (zero (m+10))

def edge (q : Nat) := potential (q%12) (block q)

theorem weight_le (m : Nat) : weight m ≤ 135 := by
  unfold weight fee
  split <;> decide

theorem weight_pos {m : Nat} (h : value 2 3 m = 0) : 1 ≤ weight m := by
  simp only [weight,zero,h,decide_true]
  unfold fee
  split <;> first | contradiction | decide

theorem weight_zero {m : Nat} (h : value 2 3 m ≠ 0) : weight m = 0 := by
  simp only [weight,zero,decide_eq_false h]
  unfold fee
  split <;> first | contradiction | rfl

theorem edge_le (q : Nat) : edge q ≤ 41391 := by
  unfold edge potential
  split <;> decide

private def child (r : Nat) (X Y : Block) :=
  fee ((3*r)%12) X.a X.b + fee ((3*r+10)%12) X.b X.c +
    fee ((3*r+20)%12) X.c Y.a

private def inequality (r : Nat) (X Y : Block) : Bool :=
  decide (100*child r X Y + potential r X ≤
    299*fee r X.y Y.y + potential ((r+10)%12) Y)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 65536 in
private theorem finite : ∀ clock : Fin 6, ∀ a b c d e f g h : Bool,
    let r := 2*clock.val+1
    let X : Block := ⟨a,b,c,d⟩
    let Y : Block := ⟨e,f,g,h⟩
    (inequality r X Y || rules.any fun R => R.matches r X Y) = true := by decide +kernel

private theorem allowed {q : Nat} (hq : 144 ≤ q) (odd : q%2 = 1) (h : Calm q) :
    inequality (q%12) (block q) (block (q+10)) = true := by
  let X := block q
  let Y := block (q+10)
  have test := finite ⟨q%12/2,by omega⟩ X.a X.b X.c X.y Y.a Y.b Y.c Y.y
  change (inequality (2*(q%12/2)+1) X Y ||
    rules.any fun R => R.matches (2*(q%12/2)+1) X Y) = true at test
  rw [show 2*(q%12/2)+1 = q%12 by omega] at test
  rcases Bool.or_eq_true_iff.mp test with good|bad
  · exact good
  obtain ⟨R,mem,failed⟩ := List.any_eq_true.mp bad
  exact False.elim (all_valid R mem q hq h failed)

/-- The endpoint potential is deliberately kept in the statement. -/
theorem step {q : Nat} (hq : 144 ≤ q) (odd : q%2 = 1) (h : Calm q) :
    100*(weight (3*q)+weight (3*q+10)+weight (3*q+20))+edge q ≤
      299*weight q+edge (q+10) := by
  have e := of_decide_eq_true (allowed hq odd h)
  unfold child at e
  rw [show (3*(q%12))%12 = (3*q)%12 by omega,
      show (3*(q%12)+10)%12 = (3*q+10)%12 by omega,
      show (3*(q%12)+20)%12 = (3*q+20)%12 by omega,
      show (q%12+10)%12 = (q+10)%12 by omega] at e
  simpa only [edge,block,weight,Nat.add_assoc,show 3*(q+10) = 3*q+30 by omega] using e

end IMark.Long.OddMass
