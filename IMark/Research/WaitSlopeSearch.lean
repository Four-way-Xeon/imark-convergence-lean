import IMark.Research.WaitGraphLoops

/-!
# Enumerating the relevant prefix slopes

The executable search uses a backwards pass over the state list to
identify states that can still reach acceptance. It then enumerates
all words of at most n letters and cuts each word into u and v. We
keep loops with a strictly positive increment in the first coordinate.
-/

namespace IMark.Driven.Joint.Slope

variable {b : Nat} {Q : Type}

abbrev Word (b : Nat) := List (Letter b)
abbrev Rate := Nat × Nat

def letters (b : Nat) : List (Letter b) :=
  (List.finRange b).flatMap fun x => (List.finRange b).map fun y => (x,y)

theorem mem_letters (d : Letter b) : d ∈ letters b := by
  exact List.mem_flatMap.mpr ⟨d.1,List.mem_finRange _,
    List.mem_map.mpr ⟨d.2,List.mem_finRange _,rfl⟩⟩

def words (b : Nat) : Nat → List (Word b)
  | 0 => [[]]
  | n+1 => let tail := words b n
           [] :: (letters b).flatMap fun d => tail.map fun w => d::w

theorem mem_words (w : Word b) (n : Nat) : w ∈ words b n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons d w =>
      rw [words,List.mem_cons]
      constructor
      · rintro (h|h)
        · contradiction
        obtain ⟨e,_,m⟩ := List.mem_flatMap.mp h
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp m
        cases eq
        exact Nat.succ_le_succ ((ih _).mp ht)
      · intro le
        exact .inr (List.mem_flatMap.mpr ⟨d,mem_letters _,
          List.mem_map.mpr ⟨w,(ih w).mpr (Nat.le_of_succ_le_succ le),rfl⟩⟩)

def cuts (w : Word b) : List (Word b × Word b) :=
  (List.range (w.length+1)).map fun i => (w.take i,w.drop i)

theorem mem_cuts (u v w : Word b) : (u,v) ∈ cuts w ↔ u++v=w := by
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    cases eq
    exact List.take_append_drop _ _
  · rintro rfl
    exact List.mem_map.mpr ⟨u.length,List.mem_range.mpr (by simp;omega),by simp⟩

def pairs (b n : Nat) := (words b n).flatMap cuts

theorem mem_pairs (u v : Word b) (n : Nat) : (u,v) ∈ pairs b n ↔ (u++v).length ≤ n := by
  constructor
  · intro m
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp m
    rw [(mem_cuts u v w).mp h]
    exact (mem_words _ _).mp hw
  · intro le
    exact List.mem_flatMap.mpr ⟨_,(mem_words _ _).mpr le,(mem_cuts _ _ _).mpr rfl⟩

variable (A : Reader b Q) [DecidableEq Q]

/-- Exactly the states at distance at most k from an accepting state. -/
def live : Nat → List Q
  | 0 => A.states.filter A.accept
  | k+1 => let prev := live k
           A.states.filter fun q => A.accept q ||
             (letters b).any (fun d => decide (A.step q d ∈ prev))

theorem mem_live (q : Q) (k : Nat) :
    q ∈ live A k ↔ ∃ w, w.length ≤ k ∧ A.accept (A.run q w)=true := by
  induction k generalizing q with
  | zero =>
    simp only [live,List.mem_filter,A.complete,true_and]
    constructor
    · exact fun h => ⟨[],Nat.zero_le _,h⟩
    rintro ⟨w,len,acc⟩
    have : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact acc
  | succ k ih =>
    simp only [live,List.mem_filter,A.complete,true_and,Bool.or_eq_true,List.any_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (acc|⟨d,_,good⟩)
      · exact ⟨[],Nat.zero_le _,acc⟩
      obtain ⟨w,len,acc⟩ := (ih _).mp good
      exact ⟨d::w,Nat.succ_le_succ len,acc⟩
    · rintro ⟨w,len,acc⟩
      cases w with
      | nil => exact .inl acc
      | cons d w =>
        exact .inr ⟨d,mem_letters _,(ih _).mpr ⟨w,Nat.le_of_succ_le_succ len,acc⟩⟩

theorem live_iff (q : Q) :
    q ∈ live A A.states.length ↔ ∃ w, A.accept (A.run q w)=true := by
  rw [mem_live]
  constructor
  · rintro ⟨w,_,acc⟩
    exact ⟨w,acc⟩
  · rintro ⟨w,acc⟩
    obtain ⟨t,l,e⟩ := A.shorten q w
    exact ⟨t,Nat.le_of_lt l,by rwa [e]⟩

structure Active (u v : Word b) : Prop where
  short : (u++v).length ≤ A.states.length
  loop : A.run A.initial (u++v)=A.run A.initial u
  grows : fst u < fst (u++v)
  finish : ∃ t, A.accept (A.run A.initial (u++t))=true

def rate (u v : Word b) : Rate := (snd (u++v)-snd u,fst (u++v)-fst u)

/-- Finite list of numerator-denominator pairs, with repeats allowed. -/
def rates : List Rate :=
  let good := live A A.states.length
  let kept := (pairs b A.states.length).filter fun (u,v) =>
    decide (A.run A.initial (u++v)=A.run A.initial u ∧ fst u < fst (u++v) ∧
      A.run A.initial u ∈ good)
  kept.map fun (u,v) => rate u v

theorem mem_rates (r : Rate) :
    r ∈ rates A ↔ ∃ u v, Active A u v ∧ rate u v = r := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,m,e⟩ := List.mem_map.mp h
    simp only [List.mem_filter,mem_pairs,decide_eq_true_eq,live_iff] at m
    obtain ⟨le,lp,pos,t,acc⟩ := m
    exact ⟨u,v,⟨le,lp,pos,t,by rwa [A.run_append]⟩,e⟩
  · rintro ⟨u,v,h,rfl⟩
    obtain ⟨t,acc⟩ := h.finish
    refine List.mem_map.mpr ⟨(u,v),?_,rfl⟩
    simp only [List.mem_filter,mem_pairs,decide_eq_true_eq,live_iff]
    exact ⟨h.short,h.loop,h.grows,t,by rwa [← A.run_append]⟩

theorem rates_pos (r : Rate) (h : r ∈ rates A) : 0 < r.2 := by
  obtain ⟨u,v,g,rfl⟩ := (mem_rates A _).mp h
  exact Nat.sub_pos_of_lt g.grows

theorem rates_small (hb : 0 < b) (r : Rate) (h : r ∈ rates A) :
    r.1 < b^A.states.length ∧ r.2 < b^A.states.length := by
  obtain ⟨u,v,g,rfl⟩ := (mem_rates A _).mp h
  have x := Nat.lt_of_lt_of_le (fst_lt hb (u++v)) (Nat.pow_le_pow_right hb g.short)
  have y := Nat.lt_of_lt_of_le (snd_lt hb (u++v)) (Nat.pow_le_pow_right hb g.short)
  exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) y,Nat.lt_of_le_of_lt (Nat.sub_le _ _) x⟩

private theorem bounded_if_empty (hb : 0 < b) (empty : rates A = []) (w : Word b)
    (acc : A.accept (A.run A.initial w)=true) : fst w < b^A.states.length := by
  by_cases short : w.length<A.states.length
  · exact Nat.lt_of_lt_of_le (fst_lt hb w) (Nat.pow_le_pow_right hb (Nat.le_of_lt short))
  obtain ⟨u,v,t,e,hv,le,lp⟩ := A.cut A.initial w (by omega)
  rw [e,A.skip _ _ _ _ lp] at acc
  have small := bounded_if_empty hb empty (u++t) acc
  have rev : fst (u++v) ≤ fst u := by
    apply Nat.le_of_not_gt
    intro pos
    have m := (mem_rates A (rate u v)).mpr ⟨u,v,⟨le,lp,pos,t,acc⟩,rfl⟩
    rw [empty] at m
    contradiction
  rw [e,fst_increment hb,Nat.sub_eq_zero_of_le rev,Nat.mul_zero,Nat.add_zero]
  exact small
termination_by w.length
decreasing_by rw [e]; simp only [List.length_append]; omega

theorem rates_nonempty (hb : 1 < b) {F : Nat → Nat}
    (read : A.Reads (fun a c => F a=c)) : rates A ≠ [] := by
  let a := b^A.states.length
  obtain ⟨w,x,y⟩ := pair_word hb a (F a)
  have acc := (read w).mpr (by rw [x,y])
  intro empty
  have h := bounded_if_empty A (by omega) empty w acc
  rw [x] at h
  exact Nat.lt_irrefl _ h

end IMark.Driven.Joint.Slope
