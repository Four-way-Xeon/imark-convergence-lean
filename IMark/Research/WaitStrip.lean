import IMark.Research.WaitOptimal

/-!
# A bounded signed register for affine score tests

Once the absolute value exceeds a cap at least the sum of the
absolute coefficients, no later digit can bring it back inside.
An overflow marker is therefore valid for every word length.
-/

namespace IMark.Driven.Joint.Height.Strip

variable {b h k : Nat} {L : Line} {z : Int}
  {u : List (Letter b)}

def mass (L : Line) := L.x.natAbs+L.y.natAbs

def follow (L : Line) (d : Letter b) (z : Int) := (b:Int)*z + score L [d]

theorem digit_bound (L : Line) (d : Letter b) :
    (score L [d]).natAbs≤(b-1)*mass L := by
  have x : d.1.val≤b-1 := by omega
  have y : d.2.val≤b-1 := by omega
  have h₁ : fst [d]=d.1.val := by simp [fst,number]
  have h₂ : snd [d]=d.2.val := by simp [snd,number]
  unfold score value
  rw [h₁,h₂,mass,Nat.mul_add]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    Nat.mul_comm L.x.natAbs,Nat.mul_comm L.y.natAbs]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ x) (Nat.mul_le_mul_right _ y)

theorem no_return (d : Letter b) (enough : mass L≤h) (over : h<z.natAbs) :
    h<(follow L d z).natAbs := by
  have positive : 1≤b := by have := d.1.isLt;omega
  have lim := Int.natAbs_add_le (follow L d z) (-score L [d])
  rw [show follow L d z + -score L [d]=(b:Int)*z by unfold follow;omega,
    Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at lim
  have hi := Nat.le_trans (digit_bound L d) (Nat.mul_le_mul_left _ enough)
  have lo := Nat.mul_le_mul_left b over
  rw [Nat.mul_succ] at lo
  rw [Nat.sub_mul,Nat.one_mul] at hi
  have := Nat.le_mul_of_pos_left h positive
  omega

/-- Values from -h to h plus an irreversible overflow state. -/
abbrev Slot (h : Nat) := Option (Fin (2*h+1))

def record (h : Nat) (z : Int) : Slot h :=
  if e : z.natAbs≤h then some ⟨(z+h).toNat,by omega⟩ else none

def recoverInt (h : Nat) (s : Fin (2*h+1)) := (s.val:Int)-h

def advance (L : Line) (r : Slot h) (d : Letter b) : Slot h :=
  match r with
  | none => none
  | some s => record h (follow L d (recoverInt h s))

theorem decode {s : Fin (2*h+1)} (e : record h z=some s) :
    z.natAbs≤h ∧ recoverInt h s=z := by
  unfold record at e
  split at e <;> try contradiction
  cases e
  unfold recoverInt
  dsimp only
  omega

theorem advance_record (d : Letter b) (enough : mass L≤h) :
    advance L (record h z) d=record h (follow L d z) := by
  cases e : record h z with
  | none =>
    have over : h<z.natAbs := by
      unfold record at e
      split at e <;> first | contradiction | omega
    unfold advance
    rw [record,dite_eq_right (Nat.not_le.mpr (no_return d enough over))]
  | some s =>
    rw [advance,(decode e).2]

theorem advance_score (d : Letter b) (enough : mass L≤h) :
    advance L (record h (score L u)) d=record h (score L (u++[d])) := by
  rw [advance_record d enough,append]
  simp only [follow,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_one]

end IMark.Driven.Joint.Height.Strip
