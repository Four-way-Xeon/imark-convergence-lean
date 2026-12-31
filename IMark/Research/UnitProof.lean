import Std

/-!
# Replay of reverse unit propagation

The two certificate formats share literals and a compact encoding.
The interpretation and the original clauses are supplied separately
for each application. All literals in a proposed learned clause are
temporarily assumed false. Each hint must give a unit clause or a
contradiction, and the final learned clause must be empty.
-/

namespace IMark.Long.ResidueHits

structure Point where
  a : Nat
  b : Nat
deriving BEq, ReflBEq, LawfulBEq

structure Literal where
  p : Point
  positive : Bool
deriving BEq, ReflBEq, LawfulBEq

abbrev Clause := List Literal

def Literal.flip (l : Literal) : Literal := ⟨l.p, !l.positive⟩

abbrev Step := List Nat × List Nat

def point (n : Nat) : Point := ⟨n / 10000000, n % 10000000⟩

def literal (n : Nat) : Literal := ⟨point (n/2), n%2 == 0⟩


end IMark.Long.ResidueHits

namespace IMark.Long.UnitProof

open ResidueHits

abbrev Input := Nat → Option Clause
abbrev Meaning := Literal → Prop

def Holds (truth : Meaning) (c : Clause) : Prop := ∃ l ∈ c, truth l

def lookup (base : Input) (db : List Clause) (r : Nat) : Option Clause :=
  if r%8 = 0 then db[r/8]? else base r

def Valid (truth : Meaning) (db : List Clause) : Prop :=
  ∀ c ∈ db, Holds truth c

variable {base : Input} {truth : Meaning} {db : List Clause} {r : Nat} {c : Clause}

private theorem lookup_sound
    (initial : ∀ r c, base r = some c → Holds truth c)
    (hd : Valid truth db) (h : lookup base db r = some c) : Holds truth c := by
  unfold lookup at h
  split at h
  · exact hd c (List.mem_of_getElem? h)
  · exact initial _ _ h

/-- All literals in `blocked` are temporarily assumed false. -/
def propagate (base : Input) (db : List Clause) : List Nat → Clause → Bool
  | [], _ => false
  | r :: rs, blocked =>
    match lookup base db r with
    | none => false
    | some c =>
      match c.filter (fun l => !blocked.contains l) with
      | [] => true
      | [l] => propagate base db rs (l.flip :: blocked)
      | _ => false

private theorem propagate_sound
    (initial : ∀ r c, base r = some c → Holds truth c)
    (opposite : ∀ l, truth l → ¬truth l.flip)
    (hd : Valid truth db) {rs : List Nat} (h : propagate base db rs c = true) :
    Holds truth c := by
  apply Classical.byContradiction
  intro hno
  induction rs generalizing c with
  | nil => contradiction
  | cons r rs ih =>
    rw [propagate] at h
    split at h
    · contradiction
    · rename_i clause he
      obtain ⟨l, hl, ht⟩ := lookup_sound initial hd he
      have hm : l ∈ clause.filter (fun z => !c.contains z) := by
        have : l ∉ c := fun hm => hno ⟨_, hm, ht⟩
        simp [hl, this]
      split at h
      · rename_i hf
        rw [hf] at hm
        contradiction
      · rename_i z hf
        rw [hf, List.mem_singleton] at hm
        subst z
        apply ih h
        rintro ⟨a, ha, hh⟩
        rcases List.mem_cons.mp ha with rfl | hm
        · exact opposite _ ht hh
        · exact hno ⟨_, hm, hh⟩
      · contradiction

def checkFrom (base : Input) : List Step → List Clause → Bool
  | [], db => match db with
    | [] => false
    | c :: _ => c.isEmpty
  | (xs, rs) :: rest, db =>
    let c := xs.map literal
    propagate base db rs c && checkFrom base rest (c :: db)

def check (base : Input) (steps : List Step) : Bool := checkFrom base steps []

theorem sound (initial : ∀ r c, base r = some c → Holds truth c)
    (opposite : ∀ l, truth l → ¬truth l.flip) {steps : List Step}
    (h : check base steps = true) : False := by
  suffices aux : ∀ db, Valid truth db → checkFrom base steps db = true → False from
    aux [] (by simp [Valid]) h
  clear h
  induction steps with
  | nil =>
    intro db hd hc
    cases db with
    | nil => contradiction
    | cons c cs =>
      cases c with
      | nil => simpa [Holds] using hd [] (by simp)
      | cons => contradiction
  | cons st steps ih =>
    obtain ⟨xs, rs⟩ := st
    intro db hd hc
    simp only [checkFrom, Bool.and_eq_true] at hc
    refine ih _ ?_ hc.2
    intro c hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact propagate_sound initial opposite hd hc.1
    · exact hd c ht

end IMark.Long.UnitProof
