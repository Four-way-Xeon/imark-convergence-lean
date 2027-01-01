import IMark.Research.PulseOdd

/-!
# Trial histories and genuine division inputs in a single certificate

A positive first coordinate denotes the genuine game at a*k+b.
A zero first coordinate denotes a trial bit at 180*k+b. Only
subtraction edges stay within the trial row. Both division edges
point back to the genuine game. The trial has no specified initial
bits, and the recurrence is used no earlier than the legal start.
-/

namespace IMark.Long.Pulse.Left

open ScaleChange (Rare)

def scales : List Nat := [1,2,3,6,9,12,18,27,36,54,72,81,108,162,216,324,648]

def Signals (n : Nat) := ∀ s ∈ scales, Rare 1 (2*s*n)

namespace OddCheck

open ResidueHits Rank

variable {p : Nat → Bool} {a b t n k x r : Nat} {c : Clause}

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def cell (k : Nat) (p : Nat → Bool) (q : Point) :=
  if q.a = 0 then p (180*k+q.b) = true else Z 1 (q.atIndex k)

private def truth (k : Nat) (p : Nat → Bool) (l : Literal) : Prop :=
  if l.positive then cell k p l.p else ¬ cell k p l.p

private def options (b : Nat) : Clause :=
  [⟨⟨0,b⟩,true⟩,⟨⟨0,b-1⟩,true⟩,⟨⟨0,b-4⟩,true⟩] ++
    (if 2 ∣ b then [⟨⟨90,b/2⟩,true⟩] else []) ++
    (if 3 ∣ b then [⟨⟨60,b/3⟩,true⟩] else [])

private def trial (b t : Nat) : Option Clause :=
  if 141 ≤ b then
    let z : Literal := ⟨⟨0,b⟩,false⟩
    if t = 2 then some [z,⟨⟨0,b-1⟩,false⟩]
    else if t = 3 then some [z,⟨⟨0,b-4⟩,false⟩]
    else if t = 4 ∧ 2 ∣ b then some [z,⟨⟨90,b/2⟩,false⟩]
    else if t = 5 ∧ 3 ∣ b then some [z,⟨⟨60,b/3⟩,false⟩]
    else if t = 6 then some (options b)
    else none
  else none

private def actual (r : Nat) : Option Clause := do
  let c ← LaneGrid.Check.standard game (point (r/8)) (r%8)
  if c.all (fun l => 0 < l.p.a) then some c else none

private def denied : Clause :=
  [⟨⟨0,161⟩,true⟩,⟨⟨0,162⟩,false⟩,⟨⟨0,163⟩,true⟩,⟨⟨0,164⟩,true⟩]

def input (r : Nat) : Option Clause :=
  if r%8 = 1 then
    let s := r/8
    if s ∈ scales ∧ 0 < s then some [⟨⟨60*s,60*s-13⟩,true⟩] else none
  else if r%8 = 7 then some denied
  else if r/8 < 10000000 then trial (r/8) (r%8)
  else actual r

def Fixed (p : Nat → Bool) (n : Nat) :=
  p (180*n-19) = false ∧ p (180*n-18) = true ∧
  p (180*n-17) = false ∧ p (180*n-16) = false

private theorem true_game (he : actual r = some c) : UnitProof.Holds (truth k p) c := by
  unfold actual at he
  cases hc : LaneGrid.Check.standard game (point (r/8)) (r%8) with
  | none => simp [hc] at he
  | some q =>
    simp only [hc,bind,Option.bind] at he
    split at he <;> try contradiction
    rename_i all
    cases he
    have good : UnitProof.Holds (LaneGrid.Check.truth game k) c :=
      LaneGrid.Check.standard_sound (s := game) (.inl ⟨rfl,rfl⟩) hc
    obtain ⟨l,hl,ok⟩ := good
    have pos : 0 < l.p.a := of_decide_eq_true (List.all_eq_true.mp all l hl)
    refine ⟨l,hl,?_⟩
    unfold LaneGrid.Check.truth game at ok
    simp only [truth,cell,Nat.ne_of_gt pos,ite_false]
    split at ok <;> rename_i e <;> simp [e] <;> exact ok

private theorem shut {d : Nat} (hd : d = 2 ∨ d = 3) (hx : 0 < x)
    (z : Z 1 x) : block 1 4 0 (d*x) = true := by
  rw [block,decide_eq_true_eq]
  right
  have div : x ∈ divisions [2,3] (d*x) := mem_divisions.mpr
    ⟨d,by simp [hd],by omega,Nat.mul_pos (by omega) hx,Nat.dvd_mul_right _ _,
      Nat.mul_div_cancel_left _ (by omega)⟩
  exact List.mem_map.mpr ⟨x,div,z⟩

private theorem gate (k : Nat) (hb : 141 ≤ b) :
    block 1 4 0 (180*k+b) = true ↔
      (2 ∣ b ∧ Z 1 (90*k+b/2)) ∨ (3 ∣ b ∧ Z 1 (60*k+b/3)) := by
  constructor
  · intro h
    rw [block,decide_eq_true_eq] at h
    rcases h with bad|active
    · omega
    rcases IMark.Long.Tracks.gate_cases active with ⟨_,z⟩|⟨_,z⟩
    · exact Or.inl ⟨by omega,by rwa [show 90*k+b/2 = (180*k+b)/2 by omega]⟩
    exact Or.inr ⟨by omega,by rwa [show 60*k+b/3 = (180*k+b)/3 by omega]⟩
  rintro (⟨_,z⟩|⟨_,z⟩)
  · rw [show 180*k+b = 2*(90*k+b/2) by omega]
    exact shut (.inl rfl) (by omega) z
  rw [show 180*k+b = 3*(60*k+b/3) by omega]
  exact shut (.inr rfl) (by omega) z

private theorem edge {x y : Point} (e : cell k p x → ¬ cell k p y) :
    UnitProof.Holds (truth k p) [⟨x,false⟩,⟨y,false⟩] := by
  by_cases h : cell k p x
  · exact ⟨⟨y,false⟩,by simp,by simpa [truth] using e h⟩
  exact ⟨⟨x,false⟩,by simp,by simpa [truth] using h⟩

private theorem play (hp : Tracks 1 4 a (block 1 4 0) p)
    (start : a+4 ≤ 180*k+141) (he : trial b t = some c) :
    UnitProof.Holds (truth k p) c := by
  unfold trial at he
  split at he <;> try contradiction
  rename_i hb
  have rule : cell k p ⟨0,b⟩ ↔
      ¬ cell k p ⟨0,b-1⟩ ∧ ¬ cell k p ⟨0,b-4⟩ ∧
      (2 ∣ b → ¬ cell k p ⟨90,b/2⟩) ∧ (3 ∣ b → ¬ cell k p ⟨60,b/3⟩) := by
    simp only [cell,Point.atIndex,ite_true,show ¬ 90 = 0 by decide,
      show ¬ 60 = 0 by decide,ite_false]
    rw [hp (180*k+b) (by omega),show 180*k+b-1 = 180*k+(b-1) by omega,
      show 180*k+b-4 = 180*k+(b-4) by omega]
    have fixed := gate k hb
    simp only [Bool.not_eq_true]
    grind
  dsimp only at he
  split at he
  · cases he
    exact edge fun z => (rule.mp z).1
  split at he
  · cases he
    exact edge fun z => (rule.mp z).2.1
  split at he
  · rename_i d
    cases he
    exact edge fun z => (rule.mp z).2.2.1 d.2
  split at he
  · rename_i d
    cases he
    exact edge fun z => (rule.mp z).2.2.2 d.2
  split at he <;> try contradiction
  cases he
  apply Classical.byContradiction
  intro none
  apply none
  refine ⟨⟨⟨0,b⟩,true⟩,by simp [options],?_⟩
  change cell k p ⟨0,b⟩
  exact rule.mpr ⟨fun z => none ⟨⟨⟨0,b-1⟩,true⟩,by simp [options],z⟩,
    fun z => none ⟨⟨⟨0,b-4⟩,true⟩,by simp [options],z⟩,
    fun d z => none ⟨⟨⟨90,b/2⟩,true⟩,by simp [options,d],z⟩,
    fun d z => none ⟨⟨⟨60,b/3⟩,true⟩,by simp [options,d],z⟩⟩

private theorem initial (hp : Tracks 1 4 a (block 1 4 0) p)
    (start : a+4 ≤ 180*k+141) (signals : Signals (k+1)) (bad : ¬ Fixed p (k+1))
    (he : input r = some c) : UnitProof.Holds (truth k p) c := by
  unfold input at he
  split at he
  · dsimp only at he
    split at he <;> try contradiction
    rename_i ok
    cases he
    let s := r/8
    have pos : 0 < s := ok.2
    refine ⟨_,List.mem_singleton_self _,?_⟩
    simp only [truth,cell,Point.atIndex,show ¬ 60*(r/8) = 0 by omega,ite_true,ite_false]
    change Z 1 (60*s*k+(60*s-13))
    rw [show 60*s*k+(60*s-13) = 30*(2*s*(k+1))-13 by
      rw [← Nat.mul_assoc 30,← Nat.mul_assoc 30,show 30*2 = 60 by decide,Nat.mul_succ]
      omega]
    exact signals s ok.1
  split at he
  · cases he
    simp [UnitProof.Holds,denied,truth,cell]
    unfold Fixed at bad
    rw [show 180*(k+1)-19 = 180*k+161 by omega,show 180*(k+1)-18 = 180*k+162 by omega,
      show 180*(k+1)-17 = 180*k+163 by omega,show 180*(k+1)-16 = 180*k+164 by omega] at bad
    grind
  split at he
  · exact play hp start he
  exact true_game he

theorem sound {data : List Step} (ok : UnitProof.check input data = true)
    (hp : Tracks 1 4 a (block 1 4 0) p)
    (start : a+4 ≤ 180*n-39) (signals : Signals n) : Fixed p n := by
  cases n with
  | zero => omega
  | succ k =>
    apply Classical.byContradiction
    intro bad
    exact UnitProof.sound (fun _ _ he => initial hp (by omega) signals bad he) (by
      intro l
      unfold truth Literal.flip
      cases e : l.positive <;> simp) ok

end OddCheck
end IMark.Long.Pulse.Left
