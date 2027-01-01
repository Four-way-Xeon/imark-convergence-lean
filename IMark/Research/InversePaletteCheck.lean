import IMark.Research.InverseQuietClass
import IMark.Research.UnitProof

/-!
# Missing a coherent nonzero residue on an inverse array

A colour is an omitted residue modulo five. The two parent colours are
fixed by multiplication by 3 and 2 respectively, the inverses of the two
divisors. A single omission in each row propagates along its whole residue.
The finite check below concerns only the first ten positions in a row.
-/

namespace IMark.Long.Inverse.Quiet.Palette

open Rank

abbrev Colour := Int → Int → Nat

structure Phase (R : Colour) : Prop where
  range : ∀ i j, 1 ≤ R i j ∧ R i j ≤ 4
  half : ∀ i j, R (i-1) j = 3*R i j%5
  third : ∀ i j, R i (j-1) = 2*R i j%5

abbrev Avoid (R : Colour) (X : Plane) := ∀ i j, X i j (R i j) = false

def bit (u r t : Nat) := ordinary u (t+5-r)

variable {u v t : Nat} {X : Plane} {R : Colour}
  (p : Phase R) (h : Law u v X) (w : Avoid R X)

include p h w in
theorem avoid (g : Star u v) (i j : Int) (tag : t%5 = R i j) :
    X i j t = false := by
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    have bound := p.range i j
    by_cases small : t < 5
    · rw [show t=R i j by omega]
      exact w i j
    have earlier := ih (t-5) (by omega) i j (by omega)
    have clear : gate X i j (t-5) = false := by
      simp only [gate, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq]
      constructor
      · intro hd
        apply ih _ (by omega)
        rw [p.half]
        omega
      intro hd
      apply ih _ (by omega)
      rw [p.third]
      omega
    have a := h i j (t-5)
    have b := h i j (t-5+u)
    have c := h i j (t-5+v)
    have sum : u+v=5 := by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    unfold Rule at a b c
    rw [show t-5+u+v=t by omega] at b
    rw [show t-5+v+u=t by omega] at c
    grind


include p in
theorem phase_at (i j : Int) (a b : Nat) :
    R (i-a) (j-b) = 3^a*(2^b*R i j)%5 := by
  induction a with
  | succ a ih =>
    rw [show i-↑(a+1)=i-a-1 by omega,p.half,ih,Nat.mul_mod_mod,Nat.pow_succ]
    congr 1
    ac_rfl
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Int.natCast_zero,Int.sub_zero]
    induction b with
    | zero =>
      have := p.range i j
      simp
      omega
    | succ b ih =>
      rw [show j-↑(b+1)=j-b-1 by omega,p.third,ih,Nat.mul_mod_mod,Nat.pow_succ]
      congr 1
      ac_rfl

namespace Check

open ResidueHits

/-- The first field encodes a pair of downward distances, the second an offset.
All recurrence inputs check that incrementing the second distance is safe. -/
private def cell (X : Plane) (i j : Int) (q : Point) :=
  X (i-↑(q.a/8)) (j-↑(q.a%8)) q.b

private def truth (X : Plane) (i j : Int) (l : Literal) := cell X i j l.p = l.positive

private def plus (q : Point) (k : Nat) : Point := ⟨q.a,q.b+k⟩
private def half (q : Point) : Point := ⟨q.a+8,q.b/2⟩
private def third (q : Point) : Point := ⟨q.a+1,q.b/3⟩

private def options (u v : Nat) (q : Point) : Clause :=
  [⟨q,true⟩,⟨plus q u,true⟩,⟨plus q v,true⟩] ++
    (if 2 ∣ q.b then [⟨half q,true⟩] else []) ++
    (if 3 ∣ q.b then [⟨third q,true⟩] else [])

private def row (u v r : Nat) (q : Point) (kind : Nat) : Option Clause :=
  if q.a%8 < 7 then
    match kind with
    | 1 => if q.b%5 = 3^(q.a/8)*(2^(q.a%8)*r)%5 then some [⟨q,false⟩] else none
    | 2 => some [⟨q,false⟩,⟨plus q u,false⟩]
    | 3 => some [⟨q,false⟩,⟨plus q v,false⟩]
    | 4 => if 2 ∣ q.b then some [⟨q,false⟩,⟨half q,false⟩] else none
    | 5 => if 3 ∣ q.b then some [⟨q,false⟩,⟨third q,false⟩] else none
    | 6 => some (options u v q)
    | _ => none
  else none

private def bad (u r : Nat) : Clause :=
  (List.range 10).map fun t => ⟨⟨0,t⟩,!(bit u r t)⟩

def input (u v r key : Nat) : Option Clause :=
  if key = 7 then some (bad u r) else
    row u v r ⟨key/8/64,key/8%64⟩ (key%8)

variable {i j : Int} {q z : Point} {r kind : Nat} {c : Clause}

include h in
private theorem rule (i j : Int) (ok : q.a%8 < 7) :
    cell X i j q = !((decide (2 ∣ q.b) && cell X i j (half q)) ||
      (decide (3 ∣ q.b) && cell X i j (third q)) ||
      cell X i j (plus q u) || cell X i j (plus q v)) := by
  unfold cell plus half third
  simp only
  rw [show i-↑((q.a+8)/8)=i-↑(q.a/8)-1 by omega,
    show (q.a+8)%8=q.a%8 by omega, show (q.a+1)/8=q.a/8 by omega,
    show j-↑((q.a+1)%8)=j-↑(q.a%8)-1 by omega]
  exact h _ _ _

private theorem edge (a : cell X i j q = true → cell X i j z = false) :
    UnitProof.Holds (truth X i j) [⟨q,false⟩,⟨z,false⟩] := by
  cases e : cell X i j q
  · exact ⟨⟨q,false⟩,by simp,e⟩
  exact ⟨⟨z,false⟩,by simp,a e⟩

private theorem pos (a : cell X i j q = true) (mem : ⟨q,true⟩ ∈ c) :
    UnitProof.Holds (truth X i j) c := ⟨_,mem,a⟩

include h in
private theorem opts (ok : q.a%8 < 7) :
    UnitProof.Holds (truth X i j) (options u v q) := by
  have play := rule h i j ok
  by_cases a : cell X i j q = true
  · exact pos a (by simp [options])
  by_cases b : cell X i j (plus q u) = true
  · exact pos b (by simp [options])
  by_cases d : cell X i j (plus q v) = true
  · exact pos d (by simp [options])
  by_cases e : 2 ∣ q.b ∧ cell X i j (half q) = true
  · exact pos e.2 (by simp [options,e.1])
  have g : 3 ∣ q.b ∧ cell X i j (third q) = true := by grind
  exact pos g.2 (by simp [options,g.1])

include p h w in
private theorem local_ok (g : Star u v) (tag : R i j = r) (eq : row u v r q kind = some c) :
    UnitProof.Holds (truth X i j) c := by
  unfold row at eq
  split at eq
  · rename_i ok
    have play := rule h i j ok
    split at eq
    · split at eq <;> try contradiction
      rename_i res
      cases eq
      refine ⟨⟨q,false⟩,by simp,?_⟩
      apply avoid p h w g
      rw [phase_at p,tag]
      exact res
    · cases eq
      apply edge
      grind
    · cases eq
      apply edge
      grind
    · split at eq <;> try contradiction
      cases eq
      apply edge
      grind
    · split at eq <;> try contradiction
      cases eq
      apply edge
      grind
    · cases eq
      exact opts h ok
    contradiction
  contradiction

def Head (u v r : Nat) :=
  ∀ (R : Colour) (X : Plane), Phase R → Law u v X → Avoid R X →
    ∀ i j, R i j = r → ∀ t, t < 10 → X i j t = bit u r t

theorem sound (g : Star u v) {data : List Step} (pass : UnitProof.check (input u v r) data = true) :
    Head u v r := by
  intro R X p h w i j tag t small
  apply Classical.byContradiction
  intro ne
  have initial (k : Nat) (z : Clause) (eq : input u v r k = some z) :
      UnitProof.Holds (truth X i j) z := by
    unfold input at eq
    split at eq
    · cases eq
      refine ⟨_,List.mem_map.mpr ⟨t,List.mem_range.mpr small,rfl⟩,?_⟩
      change cell X i j ⟨0,t⟩ = !(bit u r t)
      have flip : ∀ a b : Bool, a ≠ b → a = !b := by decide
      simpa [cell] using flip _ _ ne
    exact local_ok p h w g tag eq
  exact UnitProof.sound initial (by
    intro l
    unfold truth Literal.flip
    simp) pass

end Check

end IMark.Long.Inverse.Quiet.Palette
