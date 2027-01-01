import IMark.Research.RayPointwise

/-!
# Products over the intervals [b^i,b^(i+1))

A table of length-i digit blocks already contains every ingredient of
the i-th interval. A single pass over the nonzero first digits computes
its effect. To join many such intervals the executable implementation
keeps only the current table and the accumulated transformation.
-/

namespace IMark.Driven.Driver

variable {b N M i j p : Nat} {F : Nat → Endo M} (T : Driver b N M)

private def digit (tab : Table N M) (i : Nat) : Endo M :=
  if h : i+1 < b then fun x => tab[(T.A.first ⟨i+1,h⟩).val][x.val] else id

def shell (tab : Table N M) : Endo M := chain (T.digit tab) (b-1)

theorem shell_sound (hb : 1 < b) (read : T.Reads hb F) (k : Nat) :
    T.shell (T.table k) = steps F (b^k) (b^(k+1)-b^k) := by
  have part (m : Nat) (hm : m < b) :
      chain (T.digit (T.table k)) m = steps F (b^k) (b^k*m) := by
    induction m with
    | zero => simp [chain,steps]
    | succ m ih =>
      have next : T.digit (T.table k) m = steps F (b^k+b^k*m) (b^k) := by
        let d : Fin b := ⟨m+1,hm⟩
        have e := T.meaning hb read (Nat.succ_pos m) k
        rw [T.A.initial hb d,Nat.mul_succ,Nat.add_comm] at e
        funext x
        simp only [digit,dite_eq_left hm,table_correct]
        exact congrFun e x
      funext x
      rw [chain,ih (by omega),next,Nat.mul_succ,steps_add]
      rfl
  rw [shell,part _ (by omega),Nat.pow_succ,Nat.mul_sub,Nat.mul_one]

private def progress (s : Table N M × Endo M) : Table N M × Endo M :=
  (T.bump s.1,T.shell s.1 ∘ s.2)

def segment (i j : Nat) : Endo M :=
  (Nat.repeat T.progress j (T.table i,id)).2

private theorem first (i j : Nat) :
    (Nat.repeat T.progress j (T.table i,id)).1 = T.table (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T.bump ih

theorem segment_zero (i : Nat) : T.segment i 0 = id := rfl

theorem segment_succ (i j : Nat) :
    T.segment i (j+1) = T.shell (T.table (i+j)) ∘ T.segment i j := by
  rw [← T.first]
  rfl

theorem segment_sound (hb : 1 < b) (read : T.Reads hb F) (i j : Nat) :
    T.segment i j = steps F (b^i) (b^(i+j)-b^i) := by
  induction j with
  | zero => simp [segment_zero,steps]
  | succ j ih =>
    have lo := Nat.pow_le_pow_right (by omega : 0 < b) (show i ≤ i+j by omega)
    have hi := Nat.pow_le_pow_right (by omega : 0 < b) (show i+j ≤ i+j+1 by omega)
    funext x
    rw [segment_succ,ih,T.shell_sound hb read,
      show b^(i+(j+1))-b^i=(b^(i+j)-b^i)+(b^(i+j+1)-b^(i+j)) by
        rw [← Nat.add_assoc];omega,steps_add,Nat.add_sub_of_le lo]
    rfl

theorem segment_add (i j k : Nat) :
    T.segment i (j+k) = T.segment (i+j) k ∘ T.segment i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc j k,T.segment_succ,T.segment_succ (i+j),ih,← Nat.add_assoc]
    rfl

theorem table_shift (same : T.table i=T.table j) (k : Nat) :
    T.table (i+k)=T.table (j+k) := by
  induction k with
  | zero => exact same
  | succ k ih => exact congrArg T.bump ih

theorem segment_eq (same : T.table i=T.table j) (k : Nat) :
    T.segment i k=T.segment j k := by
  unfold segment
  rw [same]

theorem periods (loop : T.table (i+p)=T.table i) (t : Nat) :
    T.segment i (t*p) = Nat.repeat (T.segment i p) t := by
  induction t with
  | zero => rw [Nat.zero_mul];rfl
  | succ t ih =>
    rw [Nat.succ_mul,T.segment_add,T.segment_eq (T.loop loop t),ih]
    rfl

end IMark.Driven.Driver
