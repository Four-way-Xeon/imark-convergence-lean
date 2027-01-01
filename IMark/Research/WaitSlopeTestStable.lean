import IMark.Research.WaitSlopeTestTable

/-!
# Stabilization characterizes a bounded score

Stability means that one more digit improves no maximum at any
state that can reach acceptance. It implies a bound by induction on
the word length. Conversely, under any upper bound an improving loop
could be pumped to exceed the bound. Erasing a loop shows stability
between the rounds n-1 and n.
-/

namespace IMark.Driven.Joint.Height.Forward

open DP

variable {b k : Nat} {Q : Type} {A : Reader b Q} {L : Line} {B : Int}

def Closed (A : Reader b Q) (L : Line) (k : Nat) :=
  ∀ q, (∃ t, A.accept (A.run q t)=true) →
    ∀ z, Attained A L (k+1) q z → Attained A L k q z

/-- Stability at one layer bounds every future layer on useful states. -/
theorem compress (closed : Closed A L k) (w : List (Letter b))
    (live : ∃ t, A.accept (A.run (A.run A.initial w) t)=true) :
    Attained A L k (A.run A.initial w) (score L w) := by
  rcases List.eq_nil_or_concat w with empty|⟨u,d,e⟩
  · exact ⟨w,by rw [empty]; exact Nat.zero_le _,rfl,Int.le_refl _⟩
  rw [List.concat_eq_append] at e
  obtain ⟨t,h⟩ := live
  have before : ∃ t, A.accept (A.run (A.run A.initial u) t)=true := by
    refine ⟨[d]++t,?_⟩
    rwa [A.run_append,← A.run_append A.initial u [d],← e]
  obtain ⟨s,len,eq,le⟩ := compress closed u before
  apply closed _ ⟨t,h⟩
  refine ⟨s++[d],by simpa,?_,?_⟩
  · rw [e,A.run_append,eq,A.run_append A.initial u]
  rw [e,← grow_score,← grow_score]
  exact grow_mono _ _ le
termination_by w.length
decreasing_by rw [e];simp

theorem closed_of_cap (hb : 0 < b) (cap : Cap A L B) (large : A.states.length ≤ k+1) :
    Closed A L k := by
  rintro q ⟨t,acc⟩ z ⟨w,len,path,lo⟩
  by_cases short : w.length ≤ k
  · exact ⟨w,short,path,lo⟩
  obtain ⟨u,v,s,e,hv,_,loop⟩ := A.cut A.initial w (by omega)
  rw [e,A.skip _ _ _ _ loop] at path
  have ok : accepts A (u++(s++t)) := by
    unfold accepts
    rwa [← List.append_assoc,A.run_append,path]
  have small := no_gain hb cap loop ok
  refine ⟨u++s,?_,path,Int.le_trans lo ?_⟩
  · rw [e,List.length_append,List.length_append] at len
    rw [List.length_append]
    omega
  rw [e,append L (u++v),append L u s]
  exact Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left small (Int.natCast_nonneg _)) _

def under : Option Int → Option Int → Bool
  | none,_ => true
  | some _,none => false
  | some x,some y => decide (x ≤ y)

theorem under_iff (x y : Option Int) :
    under x y=true ↔ ∀ z, Reaches x z → Reaches y z := by
  cases x with
  | none => simp [under,Reaches]
  | some x =>
    constructor
    · intro h z reach
      obtain ⟨v,e,le⟩ := reach
      cases e
      cases y with
      | none => contradiction
      | some y => exact ⟨y,rfl,Int.le_trans le (of_decide_eq_true h)⟩
    · intro h
      obtain ⟨v,e,le⟩ := h x ⟨x,rfl,Int.le_refl _⟩
      rw [e]
      exact decide_eq_true le

variable [DecidableEq Q]

def stableAt (A : Reader b Q) (L : Line) (k : Nat) : Bool :=
  let prev := table A L k
  let curr := round A L prev
  (Slope.live A A.states.length).all fun q => under (lookup curr q) (lookup prev q)

theorem stableAt_iff : stableAt A L k=true ↔ Closed A L k := by
  change ((Slope.live A A.states.length).all fun q =>
    under (lookup (table A L (k+1)) q) (lookup (table A L k) q))=true ↔ _
  simp only [List.all_eq_true,Slope.live_iff,under_iff,lookup_iff,table_iff,Closed]

/-- Any fixed point bounds the whole language. Empty languages and
states unreachable from the initial state are allowed. -/
theorem cap_of_closed (closed : Closed A L k) : ∃ B, Cap A L B := by
  let xs := (table A L k).map (fun e => some e.2)
  refine ⟨(best xs).getD 0,?_⟩
  intro w ok
  have live : ∃ t, A.accept (A.run (A.run A.initial w) t)=true := ⟨[],ok⟩
  obtain ⟨x,m,le⟩ := table_iff.mpr (compress closed w live)
  have reach : Reaches (best xs) (score L w) := (best_iff xs).mpr
    ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,x,rfl,le⟩
  obtain ⟨y,e,h⟩ := reach
  rw [e]
  exact h

def bounded (A : Reader b Q) (L : Line) : Bool :=
  stableAt A L (A.states.length-1)

theorem bounded_iff (hb : 0 < b) : bounded A L=true ↔ ∃ B, Cap A L B := by
  rw [bounded,stableAt_iff]
  refine ⟨cap_of_closed,?_⟩
  rintro ⟨B,cap⟩
  exact closed_of_cap hb cap (by omega)

end IMark.Driven.Joint.Height.Forward
