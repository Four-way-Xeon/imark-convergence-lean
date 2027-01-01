import IMark.Research.WaitRange

/-!
# A digit recurrence for exact extrema

One pair of scores per state suffices. The second score requires the
first coordinate to be at least b^m. All successful paths of a given
length are treated together.
-/

namespace IMark.Driven.Joint.Height.DP

variable {b m k : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {x y z : Int} {need : Bool}

def Reaches (a : Option Int) (z : Int) : Prop :=
  ∃ x, a=some x ∧ z≤x

def higher : Option Int → Option Int → Option Int
  | none,t => t
  | t,none => t
  | some x,some y => some (if x<y then y else x)

def best : List (Option Int) → Option Int
  | [] => none
  | x::xs => higher x (best xs)

theorem higher_iff (a c : Option Int) :
    Reaches (higher a c) z ↔ Reaches a z ∨ Reaches c z := by
  cases a <;> cases c <;> simp [higher,Reaches]
  split <;> omega

theorem best_iff (xs : List (Option Int)) :
    Reaches (best xs) z ↔ ∃ a ∈ xs, Reaches a z := by
  induction xs with
  | nil => simp [best,Reaches]
  | cons a xs ih => rw [best,higher_iff,ih];simp

def bump (x : Int) (a : Option Int) := a.map fun y => x+y

theorem bump_iff (x : Int) (a : Option Int) :
    Reaches (bump x a) z ↔ Reaches a (z-x) := by
  cases a <;> simp [bump,Reaches] <;> omega

/-- An explicit alphabet in a fixed base, without any order assumption. -/
def letters (b : Nat) : List (Letter b) :=
  (List.finRange b).flatMap fun x => (List.finRange b).map fun y => (x,y)

theorem all_letters (d : Letter b) : d ∈ letters b :=
  List.mem_flatMap.mpr ⟨d.1,List.mem_finRange _,List.mem_map.mpr ⟨d.2,List.mem_finRange _,rfl⟩⟩

def Require (m : Nat) (need : Bool) (w : List (Letter b)) :=
  need=true → b^m≤fst w

def next (k m : Nat) (need : Bool) (d : Letter b) : Bool :=
  if m≤k ∧ 0<d.1.val then false else need

theorem next_iff (hb : 0<b) (d : Letter b) (w : List (Letter b)) :
    Require m need (d::w) ↔ Require m (next w.length m need d) w := by
  have ep : fst [d]=d.1.val := by simp [fst,number]
  have eq : fst (d::w)=b^w.length*d.1.val+fst w := by
    rw [show d::w=[d]++w by rfl,fst_append,ep]
  unfold Require next
  split
  · rename_i p
    have e := Nat.le_trans (Nat.pow_le_pow_right hb p.1)
      (Nat.le_mul_of_pos_right (b^w.length) p.2)
    simp [eq,show b^m≤b^w.length*d.1.val+fst w by omega]
  rename_i no
  by_cases e : d.1.val=0
  · rw [eq,e,Nat.mul_zero,Nat.zero_add]
  have lt := fst_lt hb (d::w)
  have lo := fst_lt hb w
  rw [List.length_cons] at lt
  have p := Nat.pow_le_pow_right hb (by omega : w.length+1≤m)
  have q := Nat.pow_le_pow_right hb (by omega : w.length≤m)
  constructor <;> intro f h <;> have := f h <;> omega

/-- An absent score means the subproblem has no accepting word. The
Boolean argument says that the first coordinate must still reach b^m. -/
def Possible (A : Reader b Q) (L : Line) (q : Q) (k m : Nat) (need : Bool) (z : Int) :=
  ∃ w, w.length=k ∧ A.accept (A.run q w)=true ∧ Require m need w ∧ z≤score L w

def delta (L : Line) (k : Nat) (d : Letter b) := (b^k:Nat)*score L [d]

theorem extend (hb : 0<b) (q : Q) :
    Possible A L q (k+1) m need z ↔
    ∃ d ∈ letters b, Possible A L (A.step q d) k m (next k m need d) (z-delta L k d) := by
  constructor
  · rintro ⟨_|⟨d,w⟩,len,ok,lo,hi⟩
    · simp at len
    have e : w.length=k := by simpa using len
    rw [next_iff hb,e] at lo
    rw [show d::w=[d]++w by rfl,append,e] at hi
    exact ⟨d,all_letters _,_,e,ok,lo,by unfold delta;omega⟩
  rintro ⟨d,_,w,len,ok,lo,hi⟩
  refine ⟨d::w,by simp [len],ok,?_,?_⟩
  · rw [next_iff hb,len];exact lo
  rw [show d::w=[d]++w by rfl,append,len]
  unfold delta at hi
  omega

end IMark.Driven.Joint.Height.DP
