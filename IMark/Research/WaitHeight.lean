import IMark.Research.WaitGraphLoops

/-!
# Integer scores on simultaneous numeral paths

For a bounded linear score, deleting any repeated section of a
successful path cannot lower its score. Otherwise the section can be
pumped until the score exceeds the proposed bound.
-/

namespace IMark.Driven.Joint.Height

/-- Integer slopes let the same argument treat both sides. -/
structure Line where
  x : Int
  y : Int

variable {b : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {u v w t : List (Letter b)} {B D : Int}

def value (L : Line) (a c : Nat) := L.x*(a:Int)+L.y*(c:Int)

def score (L : Line) (w : List (Letter b)) := value L (fst w) (snd w)

abbrev accepts (A : Reader b Q) (w : List (Letter b)) :=
  A.accept (A.run A.initial w)=true

def Cap (A : Reader b Q) (L : Line) (B : Int) :=
  ∀ w, accepts A w → score L w≤B

def Large (A : Reader b Q) (L : Line) (D : Int) :=
  ∀ a, ∃ w, accepts A w ∧ a≤fst w ∧ D≤score L w

theorem append (L : Line) (u t : List (Letter b)) :
    score L (u++t)=(b^t.length:Nat)*(score L u)+score L t := by
  simp only [score,value,fst_append,snd_append,Int.natCast_add,Int.natCast_mul]
  rw [Int.mul_add,Int.mul_add L.y,Int.mul_add _ (L.x*_),
    Int.mul_left_comm L.x,Int.mul_left_comm L.y]
  omega

theorem grows (hb : 0<b) (h : score L u<score L (u++v)) :
    score L (u++t)<score L ((u++v)++t) := by
  have c : (0:Int)<(b^t.length:Nat) := by have := Nat.pow_pos (n:=t.length) hb;omega
  have g := Int.mul_lt_mul_of_pos_left h c
  rw [append L (u++v),append L u t]
  omega

theorem falls (hb : 0<b) (h : score L (u++v)<score L u) :
    score L ((u++v)++t)+(b^t.length:Nat)≤score L (u++t) := by
  have c : (0:Int)<(b^t.length:Nat) := by have := Nat.pow_pos (n:=t.length) hb;omega
  have g := Int.mul_le_mul_of_nonneg_left (by omega : score L (u++v)+1≤score L u)
    (Int.le_of_lt c)
  rw [Int.mul_add,Int.mul_one] at g
  rw [append L (u++v),append L u t]
  omega

theorem jump (hb : 0<b) (h : fst u<fst (u++v)) :
    fst (u++t)<fst ((u++v)++t) := by
  have g := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (n:=t.length) hb)
  rw [fst_append (u++v),fst_append u t]
  omega

/-- Lengthening the loop keeps exactly the same score and strictly
increases the first coordinate. -/
theorem copies_score (hb : 0<b) (h : score L (u++v)=score L u)
    (active : fst u<fst (u++v)) (t : List (Letter b)) (k : Nat) :
    score L (u++(copies v k++t))=score L (u++t) ∧
    fst (u++t)+k≤fst (u++(copies v k++t)) := by
  induction k with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ k ih =>
    rw [copies,List.append_assoc,← List.append_assoc u]
    have e := jump (t:=copies v k++t) hb active
    refine ⟨Eq.trans ?_ ih.1,by omega⟩
    rw [append L (u++v),append L u (copies v k++t),h]

theorem no_gain (hb : 0<b) (cap : Cap A L B)
    (loop : A.run A.initial (u++v)=A.run A.initial u) (ok : accepts A (u++t)) :
    score L (u++v)≤score L u := by
  by_cases inc : score L u<score L (u++v)
  · have step (k : Nat) :
        score L (u++t)+(k:Int)≤score L (u++(copies v k++t)) := by
      induction k with
      | zero => simp [copies]
      | succ k ih =>
        have e := grows (t:=copies v k++t) hb inc
        rw [copies,List.append_assoc,← List.append_assoc u]
        omega
    let k := (B-score L (u++t)).toNat+1
    have acc : accepts A (u++(copies v k++t)) := by
      unfold accepts
      rw [A.pump A.initial u v t loop k]
      exact ok
    have := step k
    have := cap _ acc
    unfold k at *
    omega
  omega

theorem erase (hb : 0<b) (cap : Cap A L B)
    (loop : A.run A.initial (u++v)=A.run A.initial u)
    (ok : accepts A ((u++v)++t)) :
    accepts A (u++t) ∧ score L ((u++v)++t)≤score L (u++t) := by
  have ac : accepts A (u++t) := by
    unfold accepts at *
    rwa [A.skip A.initial u v t loop] at ok
  have h := no_gain hb cap loop ac
  refine ⟨ac,?_⟩
  rw [append L (u++v),append L u t]
  have m := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (b^t.length))
  omega

end IMark.Driven.Joint.Height
