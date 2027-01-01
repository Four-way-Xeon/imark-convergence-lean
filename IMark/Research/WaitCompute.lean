import IMark.Research.WaitTable

/-!
# Bottom-up computation of the best score

An absent entry really means that no acceptable word satisfies the
constraint. Lookup uses the supplied decidable equality and works even
when the state list is redundant.
-/

namespace IMark.Driven.Joint.Height.DP

abbrev Cell := Option Int × Option Int
abbrev Rows (Q : Type) := List (Q × Cell)

variable {b m k : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {z : Int} {need : Bool}

def init (A : Reader b Q) (q : Q) : Cell :=
  (if A.accept q then some 0 else none,none)

def pick (c : Cell) (need : Bool) := if need then c.2 else c.1

def fill (qs : List Q) (f : Q → Cell) : Rows Q := qs.map fun q => (q,f q)

theorem initial (hb : 0<b) (q : Q) :
    Reaches (pick (init A q) need) z ↔ Possible A L q 0 m need z := by
  have none : ¬ b^m≤0 := by have := Nat.pow_pos (n:=m) hb;omega
  cases need <;> cases h : A.accept q <;>
    simp [init,pick,h,Reaches,Possible,Require,Reader.run,none,score,value,fst,snd,number]

variable [DecidableEq Q]

def atState (q : Q) : Rows Q → Cell
  | [] => (none,none)
  | (p,y)::ys => if q=p then y else atState q ys

theorem read {qs : List Q} {q : Q} (h : q ∈ qs) (f : Q → Cell) :
    atState q (fill qs f)=f q := by
  induction qs with
  | nil => contradiction
  | cons p qs ih =>
    rw [fill,List.map_cons,atState]
    split
    · congr 1; exact Eq.symm (by assumption)
    rename_i ne
    exact ih ((List.mem_cons.mp h).resolve_left ne)

def entry (A : Reader b Q) (L : Line) (k m : Nat) (rs : Rows Q) (q : Q) (need : Bool) :=
  best ((letters b).map fun d =>
    bump (delta L k d) (pick (atState (A.step q d) rs) (next k m need d)))

/-- The whole previous table is evaluated once, before the two lookups
per digit and state in the next layer. -/
def build (A : Reader b Q) (L : Line) (m : Nat) : Nat → Rows Q
  | 0 => fill A.states (init A)
  | k+1 =>
    let prev := build A L m k
    fill A.states (fun q => (entry A L k m prev q false,entry A L k m prev q true))

def optimum (A : Reader b Q) (L : Line) (k m : Nat) (need : Bool) :=
  pick (atState A.initial (build A L m k)) need

theorem correct (hb : 0<b) (q : Q) :
    Reaches (pick (atState q (build A L m k)) need) z ↔ Possible A L q k m need z := by
  induction k generalizing q need z with
  | zero =>
    rw [build, read (A.complete q)]
    exact initial hb q
  | succ k ih =>
    rw [build]
    dsimp only
    rw [read (A.complete q)]
    have chosen : pick (entry A L k m (build A L m k) q false,
        entry A L k m (build A L m k) q true) need =
        entry A L k m (build A L m k) q need := by cases need <;> rfl
    rw [chosen,entry,best_iff,extend hb]
    constructor
    · rintro ⟨y,h,e⟩
      obtain ⟨d,mem,rfl⟩ := List.mem_map.mp h
      exact ⟨d,mem,(ih _).mp ((bump_iff _ _).mp e)⟩
    rintro ⟨d,mem,h⟩
    exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,(bump_iff _ _).mpr ((ih _).mpr h)⟩

theorem optimum_iff (hb : 0<b) :
    Reaches (optimum A L k m need) z ↔ Possible A L A.initial k m need z :=
  correct hb A.initial

end IMark.Driven.Joint.Height.DP
