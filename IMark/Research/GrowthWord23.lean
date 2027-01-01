import IMark.Research.GrowthCorner23
import IMark.Research.GrowthPath23

/-!
# Signed observations along an arbitrary word in 2 and 3

False means double and true means triple. The sign is unchanged at a
doubling and reversed at a tripling. Each edge needs one observed zero
and the two outer ends need one nonzero neighbour apiece. This test
is equivalent to a left pair at every vertex, for either initial sign.

The cut of a word into two subwords is arbitrary. Only the number
of triples before the cut and doubles after the cut enter the bound.
-/

namespace IMark.Long.GrowthCorner23

open GrowthLadder23 GrowthSquare Tracks
open GrowthCorner (Arms cost)

variable {s : Bool} {x n i j c : Nat} {w u v : List Bool} {P : Nat → Prop}

def Seen (s : Bool) (x : Nat) : List Bool → Prop
  | [] => Side s x
  | false :: w => Mark s (2*x) 2 ∧ Seen s (2*x) w
  | true :: w => Mark s (3*x) 3 ∧ Seen (!s) (3*x) w

def Signed (s : Bool) (x : Nat) (w : List Bool) := Side (!s) x ∧ Seen s x w

def Clear (x : Nat) : List Bool → Prop
  | [] => Left x
  | false :: w => Left x ∧ Clear (2*x) w
  | true :: w => Left x ∧ Clear (3*x) w

def doubles : List Bool → Nat
  | [] => 0
  | false :: w => doubles w + 1
  | true :: w => doubles w

def triples : List Bool → Nat
  | [] => 0
  | false :: w => triples w
  | true :: w => triples w + 1

theorem Clear.first (h : Clear x w) : Left x := by
  cases w with
  | nil => exact h
  | cons b w => cases b <;> exact h.1

private theorem mark_two (hx : 6 ≤ x) (hd : 6 ∣ x) (h : Left x) (h₂ : Left (2*x)) :
    Mark s (2*x) 2 := by
  have p := both_double (by omega) (by omega) h h₂
  cases s
  · exact p.1
  exact p.2

private theorem mark_three (hx : 6 ≤ x) (hd : 6 ∣ x) (h : Left x) (h₃ : Left (3*x)) :
    Mark s (3*x) 3 := by
  cases s
  · exact h₃.1
  change value 2 3 (3*x+3) = 0
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    exact rule.live _ (by omega) (by omega) h₃
  · rw [show 3*x+3-2=3*x+1 by omega]
    exact (h₃.quiet (by omega)).2
  intro gate
  rcases gate_cases gate with ⟨e,_⟩|⟨_,z⟩
  · omega
  rw [show (3*x+3)/3=x+1 by omega] at z
  exact (h.quiet (by omega)).2 z

private theorem both_sides (s : Bool) : Side (!s) x ∧ Side s x ↔ Quiet x := by
  cases s
  · exact and_comm
  exact Iff.rfl

theorem signed_iff (s : Bool) (hx : 6 ≤ x) (hd : 6 ∣ x) (w : List Bool) :
    Signed s x w ↔ Clear x w := by
  induction w generalizing s x with
  | nil =>
    change Side (!s) x ∧ Side s x ↔ Left x
    rw [both_sides]
    exact ⟨Quiet.left hx hd,Left.quiet (by omega)⟩
  | cons b w ih =>
    cases b
    · change Side (!s) x ∧ Mark s (2*x) 2 ∧ Seen s (2*x) w ↔
        Left x ∧ Clear (2*x) w
      have rest := ih s (x := 2*x) (by omega) (by omega)
      constructor
      · rintro ⟨a,m,t⟩
        obtain ⟨p,q⟩ := two (by omega) m
        exact ⟨((both_sides s).mp ⟨a,q⟩).left hx hd,rest.mp ⟨p,t⟩⟩
      rintro ⟨a,d⟩
      exact ⟨((both_sides s).mpr (a.quiet (by omega))).1,
        mark_two hx hd a d.first,(rest.mpr d).2⟩
    change Side (!s) x ∧ Mark s (3*x) 3 ∧ Seen (!s) (3*x) w ↔
      Left x ∧ Clear (3*x) w
    have rest := ih (!s) (x := 3*x) (by omega) (by omega)
    constructor
    · rintro ⟨a,m,t⟩
      have q := three_down (by omega) m
      refine ⟨((both_sides s).mp ⟨a,q⟩).left hx hd,rest.mp ⟨?_,t⟩⟩
      rw [Bool.not_not]
      exact three_side (by omega) m
    rintro ⟨a,d⟩
    exact ⟨((both_sides s).mpr (a.quiet (by omega))).1,
      mark_three hx hd a d.first,(rest.mpr d).2⟩

private theorem move_two (x i j : Nat) : place (2*x) i j = place x (i+1) j := by
  rw [up_two]
  unfold place
  ac_rfl

private theorem move_three (x i j : Nat) : place (3*x) i j = place x i (j+1) := by
  rw [up_three]
  unfold place
  ac_rfl

private theorem prepend_two (a : P x) (h : GrowthCorner.Path P (2*x) i j) :
    GrowthCorner.Path P x (i+1) j := by
  induction h with
  | start e =>
    apply GrowthCorner.Path.double (.start a)
    simpa [up_two,place] using e
  | double _ stop ih => exact .double ih (by rwa [move_two] at stop)
  | triple _ stop ih => exact .triple ih (by rwa [move_two] at stop)

private theorem prepend_three (a : P x) (h : GrowthCorner.Path P (3*x) i j) :
    GrowthCorner.Path P x i (j+1) := by
  induction h with
  | start e =>
    apply GrowthCorner.Path.triple (.start a)
    simpa [up_three,place] using e
  | double _ stop ih => exact .double ih (by rwa [move_three] at stop)
  | triple _ stop ih => exact .triple ih (by rwa [move_three] at stop)

theorem Clear.path (h : Clear x w) : GrowthCorner.Path Left x (doubles w) (triples w) := by
  induction w generalizing x with
  | nil => exact .start h
  | cons b w ih =>
    cases b
    · exact prepend_two h.1 (ih h.2)
    exact prepend_three h.1 (ih h.2)

theorem cut : Clear x (u++v) ↔
    Clear x u ∧ Clear (place x (doubles u) (triples u)) v := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,Clear,doubles,triples,place,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    exact ⟨fun h => ⟨h.first,h⟩,And.right⟩
  | cons b u ih =>
    cases b <;> simp only [List.cons_append,Clear,doubles,triples,ih,
      move_two,move_three,and_assoc]

/-- The lower-left corner has been shifted by all prefix doublings. -/
theorem Signed.arms (hx : 6 ≤ x) (hd : 6 ∣ x) (h : Signed s x (u++v)) :
    Arms Left (place x (doubles u) 0) (doubles v) (triples u) := by
  obtain ⟨a,b⟩ := cut.mp ((signed_iff s hx hd _).mp h)
  exact GrowthCorner.arms_of_paths rule (by omega) (by omega) a.path b.path

theorem Signed.lower (hx : 12 ≤ x) (hd : 6 ∣ x) (h : Signed s x (u++v))
    (bound : PaperBound 2 3 c) : 5*((cost (doubles v) (triples u)-2)/2)+3 ≤ c := by
  apply (h.arms (by omega) hd).lower rule (.inr ⟨rfl,rfl⟩) _ _ bound
  · exact Nat.le_trans hx (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  exact Nat.dvd_mul_left_of_dvd (by omega : 3 ∣ x) _

private theorem rep_two (i : Nat) :
    doubles (List.replicate i false) = i ∧ triples (List.replicate i false) = 0 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => simp [List.replicate_succ,doubles,triples,ih.1,ih.2]

private theorem rep_three (j : Nat) :
    doubles (List.replicate j true) = 0 ∧ triples (List.replicate j true) = j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih => simp [List.replicate_succ,doubles,triples,ih.1,ih.2]

private theorem straight_two (h : ∀ a, a ≤ i → Left (place x a 0)) :
    Clear x (List.replicate i false) := by
  induction i generalizing x with
  | zero => simpa [place,Clear] using h 0 (by omega)
  | succ i ih =>
    rw [List.replicate_succ,Clear]
    exact ⟨by simpa [place] using h 0 (by omega),
      ih fun a ha => by rw [move_two];exact h _ (by omega)⟩

private theorem straight_three (h : ∀ b, b ≤ j → Left (place x 0 b)) :
    Clear x (List.replicate j true) := by
  induction j generalizing x with
  | zero => simpa [place,Clear] using h 0 (by omega)
  | succ j ih =>
    rw [List.replicate_succ,Clear]
    exact ⟨by simpa [place] using h 0 (by omega),
      ih fun b hb => by rw [move_three];exact h _ (by omega)⟩

/-- No restriction on the other letters in either part of the word. -/
def Long (s : Bool) :=
  ∀ k, ∃ x u v, 12 ≤ x ∧ 6 ∣ x ∧ k ≤ triples u ∧ k ≤ doubles v ∧ Signed s x (u++v)

theorem long_iff (s : Bool) : Long s ↔ OffsetGrid.Unbounded 2 3 := by
  constructor
  · intro h k
    obtain ⟨x,u,v,hx,hd,tu,dv,q⟩ := h (k+1)
    have high : 3 ≤ place x (doubles u) 0 :=
      Nat.le_trans (by omega : 3 ≤ x) (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
    have mult : 3 ∣ place x (doubles u) 0 :=
      Nat.dvd_mul_left_of_dvd (by omega : 3 ∣ x) _
    have w := (q.arms (by omega) hd).weight rule high mult dv tu
    have a := Nat.lt_pow_self (n := k+1) (a := 2) (by decide)
    have b := Nat.lt_pow_self (n := k+1) (a := 3) (by decide)
    unfold cost at w
    exact ⟨place (place x (doubles u) 0) (k+1) (k+1),by omega⟩
  intro h k
  obtain ⟨x,hx,t⟩ := tests h k k 1
  have a := (t s).arms (by omega)
  refine ⟨6*x,List.replicate k true,List.replicate k false,by omega,by omega,
    by rw [(rep_three k).2];omega,by rw [(rep_two k).1];omega,?_⟩
  apply (signed_iff s (by omega) (by omega) _).mpr
  apply cut.mpr
  refine ⟨straight_three a.vertical,?_⟩
  rw [(rep_three k).1,(rep_three k).2]
  apply straight_two
  intro i hi
  have e : place (place (6*x) 0 k) i 0 = place (6*x) i k := by
    simp only [place,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    ac_rfl
  rw [e]
  exact a.horizontal i hi

theorem Long.no_uniform (h : Long s) : ¬ ∃ c, PaperBound 2 3 c :=
  (consequences (quiet_iff.mpr ((long_iff s).mp h))).1

end IMark.Long.GrowthCorner23
