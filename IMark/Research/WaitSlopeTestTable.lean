import IMark.Research.WaitCompute
import IMark.Research.WaitSlopeSearch

/-!
# Forward maximum scores in a simultaneous reader

After k rounds a row for q holds the best score of any word of length
at most k leading to q. Unreachable states have no row. The table may
contain repeated identical rows when the supplied state list repeats a
state. In all cases at most n rows survive, and each next round examines
at most n*(1+b*b) proposals. Only the previous round is needed.
-/

namespace IMark.Driven.Joint.Height.Forward

open DP

abbrev Table (Q : Type) := List (Q × Int)

variable {b k : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {q : Q} {z : Int} {rs : Table Q}

/-- The threshold z is met in the row for q. -/
def Seen (rs : Table Q) (q : Q) (z : Int) := ∃ x, (q,x) ∈ rs ∧ z ≤ x

def grow (L : Line) (d : Letter b) (x : Int) := (b:Int)*x + score L [d]

theorem grow_score (L : Line) (w : List (Letter b)) (d : Letter b) :
    grow L d (score L w) = score L (w++[d]) := by
  rw [append]
  simp [grow]

theorem grow_mono (L : Line) (d : Letter b) {x y : Int} (le : x ≤ y) :
    grow L d x ≤ grow L d y :=
  Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg b)) _

def offers (A : Reader b Q) (L : Line) (rs : Table Q) : Table Q :=
  rs ++ rs.flatMap fun (p,x) => (letters b).map fun d => (A.step p d,grow L d x)

theorem offers_iff :
    Seen (offers A L rs) q z ↔ Seen rs q z ∨
      ∃ p d x, A.step p d=q ∧ Seen rs p x ∧ z ≤ grow L d x := by
  constructor
  · rintro ⟨y,m,le⟩
    rcases List.mem_append.mp m with h|h
    · exact .inl ⟨_,h,le⟩
    obtain ⟨⟨p,x⟩,mem,g⟩ := List.mem_flatMap.mp h
    obtain ⟨d,_,e⟩ := List.mem_map.mp g
    cases e
    exact .inr ⟨p,d,x,rfl,⟨x,mem,Int.le_refl _⟩,le⟩
  · rintro (⟨x,h,le⟩|⟨p,d,x,rfl,⟨y,h,xy⟩,lo⟩)
    · exact ⟨x,List.mem_append.mpr (.inl h),le⟩
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨(p,y),h,List.mem_map.mpr ⟨d,all_letters d,rfl⟩⟩)),Int.le_trans lo (grow_mono L d xy)⟩

variable [DecidableEq Q]

def lookup (rs : Table Q) (q : Q) : Option Int :=
  best (rs.map fun (p,x) => if p=q then some x else none)

theorem lookup_iff : Reaches (lookup rs q) z ↔ Seen rs q z := by
  rw [lookup,best_iff]
  constructor
  · rintro ⟨a,h,x,eq,le⟩
    obtain ⟨⟨p,y⟩,m,rfl⟩ := List.mem_map.mp h
    dsimp only at eq
    split at eq
    · rename_i e
      subst p
      cases eq
      exact ⟨_,m,le⟩
    contradiction
  · rintro ⟨x,m,le⟩
    exact ⟨_,List.mem_map.mpr ⟨(q,x),m,rfl⟩,x,by simp,le⟩

def pack (A : Reader b Q) (rs : Table Q) : Table Q :=
  A.states.filterMap fun q => (lookup rs q).map fun x => (q,x)

theorem pack_iff : Seen (pack A rs) q z ↔ Seen rs q z := by
  rw [← lookup_iff (rs:=rs)]
  constructor
  · rintro ⟨x,h,le⟩
    obtain ⟨p,_,m⟩ := List.mem_filterMap.mp h
    obtain ⟨y,eq,e⟩ := Option.map_eq_some_iff.mp m
    cases e
    exact ⟨_,eq,le⟩
  · rintro ⟨x,h,le⟩
    exact ⟨x,List.mem_filterMap.mpr
      ⟨q,A.complete _,Option.map_eq_some_iff.mpr ⟨x,h,rfl⟩⟩,le⟩

def round (A : Reader b Q) (L : Line) (rs : Table Q) : Table Q :=
  pack A (offers A L rs)

def table (A : Reader b Q) (L : Line) : Nat → Table Q
  | 0 => [(A.initial,0)]
  | k+1 => round A L (table A L k)

theorem table_length (A : Reader b Q) (L : Line) (k : Nat) :
    (table A L k).length ≤ A.states.length := by
  cases k with
  | zero => exact List.length_pos_of_mem (A.complete A.initial)
  | succ k => exact List.length_filterMap_le _ _

private theorem letters_length (b : Nat) : (letters b).length=b*b := by
  have count (xs : List (Fin b)) :
      (xs.flatMap fun x => (List.finRange b).map fun y => (x,y)).length = xs.length*b := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_finRange,List.length_cons,ih,Nat.succ_mul]; omega
  simpa only [letters,List.length_finRange] using count (List.finRange b)

omit [DecidableEq Q] in
private theorem offers_length (A : Reader b Q) (L : Line) (rs : Table Q) :
    (offers A L rs).length = rs.length*(1+b*b) := by
  have count (xs : Table Q) :
      (xs.flatMap fun (p,x) => (letters b).map fun d => (A.step p d,grow L d x)).length =
        xs.length*(b*b) := by
    induction xs with
    | nil => simp
    | cons h xs ih =>
      obtain ⟨p,x⟩ := h
      simp only [List.flatMap_cons,List.length_append,List.length_map,
        letters_length,List.length_cons,ih,Nat.succ_mul]
      omega
  rw [offers,List.length_append,count,Nat.mul_add,Nat.mul_one]

theorem proposal_bound (A : Reader b Q) (L : Line) (k : Nat) :
    (offers A L (table A L k)).length ≤ A.states.length*(1+b*b) := by
  rw [offers_length]
  exact Nat.mul_le_mul_right _ (table_length A L k)

def Attained (A : Reader b Q) (L : Line) (k : Nat) (q : Q) (z : Int) :=
  ∃ w, w.length ≤ k ∧ A.run A.initial w=q ∧ z ≤ score L w

theorem table_iff : Seen (table A L k) q z ↔ Attained A L k q z := by
  induction k generalizing q z with
  | zero =>
    constructor
    · rintro ⟨x,h,le⟩
      simp only [table,List.mem_singleton,Prod.mk.injEq] at h
      refine ⟨[],Nat.zero_le _,h.1.symm,?_⟩
      rw [h.2] at le
      simpa [score,value,fst,snd,number] using le
    · rintro ⟨w,len,rfl,le⟩
      have e : w=[] := List.length_eq_zero_iff.mp (by omega)
      subst w
      exact ⟨0,List.mem_singleton_self _,by simpa [score,value,fst,snd,number] using le⟩
  | succ k ih =>
    rw [table,round,pack_iff,offers_iff]
    constructor
    · rintro (h|⟨p,d,x,rfl,h,le⟩)
      · obtain ⟨w,len,e,lo⟩ := ih.mp h
        exact ⟨w,by omega,e,lo⟩
      obtain ⟨w,len,rfl,lo⟩ := ih.mp h
      refine ⟨w++[d],by simpa,by rw [A.run_append];rfl,?_⟩
      rw [← grow_score]
      exact Int.le_trans le (grow_mono _ _ lo)
    · rintro ⟨w,len,rfl,le⟩
      rcases List.eq_nil_or_concat w with e|⟨s,d,e⟩
      · exact .inl (ih.mpr ⟨w,by rw [e];exact Nat.zero_le _,rfl,le⟩)
      rw [List.concat_eq_append] at e
      subst w
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      exact .inr ⟨A.run A.initial s,d,score L s,by rw [A.run_append];rfl,
        ih.mpr ⟨s,by omega,rfl,Int.le_refl _⟩,by rwa [grow_score]⟩

end IMark.Driven.Joint.Height.Forward
