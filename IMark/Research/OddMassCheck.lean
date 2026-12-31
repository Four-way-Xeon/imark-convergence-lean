import IMark.Research.LaneCheck

/-!
# Excluding local patterns at two successive ternary levels

A block at q records the zeros at 3q, 3q+10, 3q+20 and q.
A forbidden pattern specifies some bits of two successive blocks,
the second starting at q+10. The only local assumptions are that
the left exceptions are absent in three quotient rows.
-/

namespace IMark.Long.OddMass

open ResidueHits

structure Block where
  a : Bool
  b : Bool
  c : Bool
  y : Bool

def zero (m : Nat) := decide (value 2 3 m = 0)

def block (q : Nat) : Block := ⟨zero (3*q),zero (3*q+10),zero (3*q+20),zero q⟩

def read (X Y : Block) (i : Nat) : Bool :=
  match i with
  | 0 => X.a
  | 1 => X.b
  | 2 => X.c
  | 3 => X.y
  | 4 => Y.a
  | 5 => Y.b
  | 6 => Y.c
  | _ => Y.y

/-- A common top window around 3q. Each tested position m is one
before a centre on its row. The modulus condition is on d*(m+1). -/
def Calm (q : Nat) : Prop :=
  ∀ d ∈ [1,3,9], ∀ m, 3*q ≤ d*m+128 → d*m ≤ 3*q+180 →
    (d*(m+1))%5 = (3*q)%5 → value 2 3 m ≠ 0

structure Rule where
  clock : Nat
  count : Nat
  tests : List (Nat × Bool)

def Rule.matches (R : Rule) (r : Nat) (X Y : Block) : Bool :=
  R.clock == r && R.tests.all fun a => read X Y a.1 == a.2

namespace Check

private def spec : LaneGrid.Check.Spec := ⟨2,3,0,0,0⟩

private def stride (R : Rule) := 12*R.count
private def start (R : Rule) (j : Nat) := 144+R.clock+12*j

private def sample (R : Rule) (j i : Nat) : Point :=
  if i%4 = 3 then ⟨stride R,start R j+10*(i/4)⟩
  else ⟨3*stride R,3*start R j+30*(i/4)+10*(i%4)⟩

private def banned (R : Rule) (j : Nat) (p : Point) : Bool :=
  [1,3,9].any fun d => decide (d*p.a = 3*stride R ∧
    3*start R j ≤ d*p.b+128 ∧ d*p.b ≤ 3*start R j+180 ∧
    (d*(p.b+1))%5 = (3*start R j)%5)

private def input (R : Rule) (j n : Nat) : Option Clause :=
  let p : Point := ⟨n/8/4096,n/8%4096⟩
  if n%8 = 1 then
    if banned R j p then some [⟨p,false⟩] else none
  else if n%8 = 7 then
    match R.tests[n/8]? with
    | some (i,b) => if i < 8 then some [⟨sample R j i,b⟩] else none
    | none => none
  else LaneGrid.Check.standard spec p (n%8)

def check (R : Rule) (data : List (List Step)) : Bool :=
  decide (0 < R.count) && (List.range R.count).all fun j =>
    UnitProof.check (input R j) (data[j]?.getD [])

variable {R : Rule} {k q i j : Nat}

private theorem sample_read (eq : q = stride R*k+start R j) (hi : i < 8) :
    read (block q) (block (q+10)) i = zero ((sample R j i).atIndex k) := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [read,block,sample,Point.atIndex,Nat.mul_assoc] <;> congr 1 <;> omega

private theorem game (h : Calm q) (eq : q = stride R*k+start R j)
    (hit : R.matches (q%12) (block q) (block (q+10)) = true)
    {data : List Step} (ok : UnitProof.check (input R j) data = true) : False := by
  have initial : ∀ n c, input R j n = some c →
      UnitProof.Holds (LaneGrid.Check.truth spec k) c := by
    intro n c he
    let p : Point := ⟨n/8/4096,n/8%4096⟩
    simp only [input] at he
    split at he
    · split at he <;> try contradiction
      rename_i hp
      cases he
      refine ⟨⟨p,false⟩,List.mem_singleton_self _,?_⟩
      obtain ⟨d,hd,ha⟩ := List.any_eq_true.mp hp
      change decide (d*p.a = 3*stride R ∧ 3*start R j ≤ d*p.b+128 ∧
        d*p.b ≤ 3*start R j+180 ∧ (d*(p.b+1))%5 = (3*start R j)%5) = true at ha
      obtain ⟨s,lo,hi,res⟩ := of_decide_eq_true ha
      have id : d*p.atIndex k = 3*(stride R*k)+d*p.b := by
        unfold Point.atIndex
        rw [Nat.mul_add,← Nat.mul_assoc,s,Nat.mul_assoc]
      have id' : d*(p.atIndex k + 1) = 3*(stride R*k)+d*(p.b+1) := by
        rw [Nat.mul_succ,Nat.mul_succ,id,Nat.add_assoc]
      change value 2 3 (p.atIndex k) ≠ 0
      exact h _ hd _ (by omega) (by omega) (by omega)
    split at he
    · split at he <;> try contradiction
      rename_i a b get
      split at he <;> try contradiction
      rename_i hi
      cases he
      refine ⟨⟨sample R j a,b⟩,List.mem_singleton_self _,?_⟩
      simp only [Rule.matches,Bool.and_eq_true] at hit
      have hs := List.all_eq_true.mp hit.2 (a,b)
        (List.mem_of_getElem? get)
      have hbit : read (block q) (block (q+10)) a = b := by simpa using hs
      rw [sample_read eq hi] at hbit
      cases b <;> simpa [LaneGrid.Check.truth,spec,zero] using hbit
    exact LaneGrid.Check.standard_sound (s := spec) (.inr ⟨rfl,rfl⟩) he
  exact UnitProof.sound initial (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp_all) ok

def Valid (R : Rule) : Prop :=
  ∀ q, 144 ≤ q → Calm q → R.matches (q%12) (block q) (block (q+10)) ≠ true

theorem valid {data : List (List Step)} (ok : check R data = true) : Valid R := by
  intro q hq h hit
  have clock : R.clock = q%12 := by
    have h' := hit
    simp only [Rule.matches,Bool.and_eq_true] at h'
    simpa using h'.1
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨positive,all⟩ := ok
  have pos : 0 < R.count := of_decide_eq_true positive
  let n := (q-144)/12
  let k := n/R.count
  let j := n%R.count
  have hj : j < R.count := Nat.mod_lt _ pos
  have decomp : R.count*k+j = n := Nat.div_add_mod _ _
  have eq : q = stride R*k+start R j := by
    unfold stride start
    rw [Nat.mul_assoc 12 R.count]
    have hn : n = (q-144)/12 := rfl
    omega
  exact game h eq hit (List.all_eq_true.mp all j (List.mem_range.mpr hj))

end Check
end IMark.Long.OddMass
