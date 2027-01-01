import IMark.Research.PulseMergeModel

/-!
# Meaning of the variables and the prediction rules

Positive slopes denote genuine heaps. A zero slope reserves two
ranges of indices for a prediction and for a final difference.
Only the prediction uses internally propagated subtraction outcomes.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

namespace Case

variable (s : Case) {k i j a t : Nat} {f : Nat → Nat} {p : Point} {c : Clause}

def game (s : Case) : LaneGrid.Check.Spec := ⟨s.u,s.v,0,0,0⟩
def real (s : Case) (i : Nat) : Point := ⟨s.slope,i⟩
def guess (i : Nat) : Point := ⟨0,i⟩
def diff (i : Nat) : Point := ⟨0,10000+i⟩

def atom (s : Case) (k : Nat) (f : Nat → Nat) (p : Point) : Prop :=
  if 0<p.a then value s.u s.v (p.atIndex k)=0
  else if p.b<10000 then f (s.top k p.b)=0
  else s.Mismatch k f (p.b-10000)

def eval (s : Case) (k : Nat) (f : Nat → Nat) (l : Literal) : Prop :=
  if l.positive then s.atom k f l.p else ¬s.atom k f l.p

theorem read_real (valid : s.Valid) :
    s.atom k f (s.real i) ↔ value s.u s.v (s.top k i)=0 := by
  simp [atom,real,s.pos valid,Point.atIndex,top]

theorem read_guess (hi : i<10000) :
    s.atom k f (guess i) ↔ f (s.top k i)=0 := by
  simp [atom,guess,hi]

theorem read_diff (i : Nat) : s.atom k f (diff i) ↔ s.Mismatch k f i := by
  simp [atom,diff,show ¬10000+i<10000 by omega]

private theorem div_read (valid : s.Valid) (d : Nat) (hd : d=2 ∨ d=3) (le : d∣i) :
    s.atom k f ((s.real i).div d) ↔ value s.u s.v (s.top k i/d)=0 := by
  have p := s.pos valid
  have a : 6≤s.slope := by unfold slope at *;omega
  have b : 0<s.slope/d := by rcases hd with rfl|rfl <;> omega
  rw [atom,ite_eq_left (show 0<((s.real i).div d).a from b)]
  simp only [real,Point.div,Point.atIndex]
  rcases hd with rfl|rfl
  · rw [s.double le]
  · rw [s.triple le]

theorem gate (valid : s.Valid) (lo : s.base≤i) :
    0 ∈ divValues s.u s.v (s.top k i) ↔
      (2∣i ∧ s.atom k f ((s.real i).div 2)) ∨
      (3∣i ∧ s.atom k f ((s.real i).div 3)) := by
  have e : s.top k i=6*(s.d*k)+i := by unfold top slope;rw [Nat.mul_assoc]
  have pos : 0<s.top k i := by unfold base at lo;omega
  constructor
  · intro g
    rcases Tracks.gate_cases g with ⟨dv,z⟩|⟨dv,z⟩
    · have r : 2∣i := by omega
      exact .inl ⟨r,(s.div_read valid 2 (.inl rfl) r).mpr z⟩
    have r : 3∣i := by omega
    exact .inr ⟨r,(s.div_read valid 3 (.inr rfl) r).mpr z⟩
  intro g
  apply List.mem_map.mpr
  rcases g with ⟨h,p⟩|⟨h,p⟩
  · exact ⟨s.top k i/2,mem_divisions.mpr ⟨2,by simp,by decide,pos,by omega,rfl⟩,
      (s.div_read valid 2 (.inl rfl) h).mp p⟩
  exact ⟨s.top k i/3,mem_divisions.mpr ⟨3,by simp,by decide,pos,by omega,rfl⟩,
    (s.div_read valid 3 (.inr rfl) h).mp p⟩

def options (s : Case) (i : Nat) : List Point :=
  [guess (i-s.u),guess (i-s.v)] ++
  (if 2∣i then [(s.real i).div 2] else []) ++
  (if 3∣i then [(s.real i).div 3] else [])

theorem update (valid : s.Valid) (h : Follows s.u s.v a f)
    (ready : a+s.v ≤ s.top k s.base) (lo : s.base≤i) (hi : i<10000) :
    s.atom k f (guess i) ↔ ¬ ∃ q ∈ s.options i, s.atom k f q := by
  have mv : s.v≤i := by unfold base v at *;omega
  have mu : s.u≤i := by have := valid.1; unfold base at lo;omega
  have now : a+s.v≤s.top k i := by unfold top at *;omega
  rw [s.read_guess hi,Tracks.zero_iff h now,s.sub _ mv,s.sub _ mu,s.gate (f:=f) valid lo]
  have eq₁ := s.read_guess (f:=f) (k:=k) (by omega : i-s.u<10000)
  have eq₂ := s.read_guess (f:=f) (k:=k) (by omega : i-s.v<10000)
  by_cases e : 2∣i <;> by_cases g : 3∣i <;>
    simp [options,e,g,eq₁,eq₂] <;> grind

/-- A prediction clause either rules out two simultaneous zeroes or
requires at least one zero among the heap and its moves. -/
def play (s : Case) (i t : Nat) : Option Clause :=
  if s.base≤i ∧ i<10000 then
    if t=6 then some ((guess i :: s.options i).map fun p => ⟨p,true⟩)
    else if t=2 then some [⟨guess i,false⟩,⟨guess (i-s.u),false⟩]
    else if t=3 then some [⟨guess i,false⟩,⟨guess (i-s.v),false⟩]
    else if t=4 ∧ 2∣i then some [⟨guess i,false⟩,⟨(s.real i).div 2,false⟩]
    else if t=5 ∧ 3∣i then some [⟨guess i,false⟩,⟨(s.real i).div 3,false⟩]
    else none
  else none

theorem play_sound (valid : s.Valid) (h : Follows s.u s.v a f)
    (ready : a+s.v ≤ s.top k s.base) (he : s.play i t=some c) :
    UnitProof.Holds (s.eval k f) c := by
  unfold play at he
  split at he <;> try contradiction
  rename_i bounds
  have upd := s.update valid h ready bounds.1 bounds.2
  have neg (q : Point) (m : q ∈ s.options i) :
      UnitProof.Holds (s.eval k f) [⟨guess i,false⟩,⟨q,false⟩] := by
    by_cases e : s.atom k f (guess i)
    · exact ⟨⟨q,false⟩,by simp,show ¬s.atom k f q from fun z => upd.mp e ⟨q,m,z⟩⟩
    exact ⟨⟨guess i,false⟩,by simp,e⟩
  split at he
  · cases he
    by_cases e : s.atom k f (guess i)
    · exact ⟨⟨guess i,true⟩,List.mem_cons_self,e⟩
    obtain ⟨q,m,z⟩ := Classical.byContradiction (fun p => e (upd.mpr p))
    exact ⟨⟨q,true⟩,List.mem_map.mpr ⟨q,List.mem_cons_of_mem _ m,rfl⟩,z⟩
  split at he
  · cases he;exact neg _ (by simp [options])
  split at he
  · cases he;exact neg _ (by simp [options])
  split at he
  · rename_i l;cases he;exact neg _ (by simp [options,l.2])
  split at he
  · rename_i l;cases he;exact neg _ (by simp [options,l.2])
  contradiction

end Case

end IMark.Long.Pulse.Sixth.Merge
