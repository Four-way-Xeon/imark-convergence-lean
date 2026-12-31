import IMark.Research.ResidueFamilyFour
import IMark.Research.ResidueFamilyTriples

/-!
# The exact number of distinct binary futures

Take an arbitrary binary seed and allow *arbitrary* blocking inputs.
After `k` updates, how many different response functions to future
inputs can there be? For {1,4} the answer is 12, 10, 8 and then 7.
For {2,3} it is always 5. The two four-letter experiments 0100 and
1010 distinguish every pair of inequivalent histories in either game.

These counts concern binary prediction under unrestricted inputs. They
do not assert that two such experiments can occur at the same heap in
the real game.
-/

namespace IMark.Long.Prediction

open Rank

variable {u v k n x y : Nat}

abbrev Response := List Bool → Bool

/-- For a nonempty future word, return the output at its last letter.
Taking all prefixes recovers every output. The empty test is ignored. -/
def response (u v x : Nat) : Response
  | [] => false
  | b::w => (feed u v (step u v b x) w).testBit 0

theorem response_follows {B p : Nat → Bool} {a : Nat} (g : Star u v)
    (hp : Tracks u v a B p) (k : Nat) :
    response u v (frame u p a) (letters B v a (k+1)) = p (a+v+k) := by
  change (feed u v (frame u p a) (letters B v a (k+1))).testBit 0 = _
  rw [feed_letters g hp, frame_last g]
  have := g.pos
  rw [show a+(k+1)+(v-1) = a+v+k by omega]

def tests (f : Response) : List Bool :=
  [f [false], f [false,true], f [false,true,false], f [false,true,false,false],
   f [true], f [true,false], f [true,false,true], f [true,false,true,false]]

private theorem step_lt (g : Star u v) (hx : x < 2^v) (b : Bool) :
    step u v b x < 2^v := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide +kernel : ∀ z : Fin 16, ∀ b, step 1 4 b z.val < 16) ⟨x,hx⟩ b
  · exact (by decide +kernel : ∀ z : Fin 8, ∀ b, step 2 3 b z.val < 8) ⟨x,hx⟩ b

private def closed (u v : Nat) : Prop :=
  ∀ a b : Fin (2^v), tests (response u v a.val) = tests (response u v b.val) →
    ∀ h, (step u v h a.val).testBit 0 = (step u v h b.val).testBit 0 ∧
      tests (response u v (step u v h a.val)) = tests (response u v (step u v h b.val))

set_option maxHeartbeats 3000000 in
private theorem closure (g : Star u v) : closed u v := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold closed <;> decide +kernel

/-- Agreement on two concrete experiments is equivalent to agreement
on every word of every length. -/
theorem complete (g : Star u v) (hx : x < 2^v) (hy : y < 2^v) :
    tests (response u v x) = tests (response u v y) ↔ response u v x = response u v y := by
  refine ⟨fun h => ?_, congrArg tests⟩
  funext w
  induction w generalizing x y with
  | nil => rfl
  | cons b w ih =>
    have e := closure g ⟨x,hx⟩ ⟨y,hy⟩ h b
    cases w with
    | nil => exact e.1
    | cons c w => exact ih (step_lt g hx b) (step_lt g hy b) e.2

private def advance (u v : Nat) (xs : List Nat) :=
  (List.range (2^v)).filter fun y => xs.any fun x =>
    step u v false x == y || step u v true x == y

/-- Exactly the histories attainable after `k` arbitrary updates. -/
def histories (u v : Nat) : Nat → List Nat
  | 0 => List.range (2^v)
  | k+1 => advance u v (histories u v k)

private theorem in_range (hx : x ∈ histories u v k) : x < 2^v := by
  cases k with
  | zero => exact List.mem_range.mp hx
  | succ k => exact List.mem_range.mp (List.mem_filter.mp hx).1

theorem reachable (g : Star u v) :
    y ∈ histories u v k ↔ ∃ x w, x < 2^v ∧ w.length = k ∧ feed u v x w = y := by
  induction k generalizing y with
  | zero => simp [histories,feed]
  | succ k ih =>
    simp only [histories, advance, List.mem_filter, List.mem_range, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_,z,hz,he⟩
      obtain ⟨x,w,hx,hw,rfl⟩ := ih.mp hz
      rcases he with rfl|rfl
      · exact ⟨x,w++[false],hx,by simp [hw],by simp [feed]⟩
      · exact ⟨x,w++[true],hx,by simp [hw],by simp [feed]⟩
    · rintro ⟨x,w,hx,hw,rfl⟩
      rcases List.eq_nil_or_concat w with rfl | ⟨w,b,rfl⟩
      · simp at hw
      rw [List.concat_eq_append] at hw ⊢
      have hz : feed u v x w ∈ histories u v k :=
        ih.mpr ⟨x,w,hx,by simpa using hw,rfl⟩
      have he : feed u v x (w++[b]) = step u v b (feed u v x w) := by simp [feed]
      rw [he]
      exact ⟨step_lt g (in_range hz) _, _, hz, by cases b <;> simp⟩

/-- A list of `n` forecasts covers every history after `k` updates.
Forecasts may be arbitrary functions of the subsequent input. -/
def Covers (u v k n : Nat) : Prop :=
  ∃ fs : List Response, fs.length = n ∧ ∀ x ∈ histories u v k, response u v x ∈ fs

private def answers (u v k : Nat) :=
  ((histories u v k).map (fun x => tests (response u v x))).eraseDups

private theorem precise (g : Star u v) (hd : (answers u v k).Nodup) :
    Covers u v k (answers u v k).length ∧ ∀ n, Covers u v k n → (answers u v k).length ≤ n := by
  have pick (a : List Bool) (ha : a ∈ answers u v k) :
      ∃ x ∈ histories u v k, tests (response u v x) = a :=
    List.mem_map.mp (List.mem_eraseDups.mp ha)
  constructor
  · classical
    let rep (a : List Bool) := if ha : a ∈ answers u v k then
      Classical.choose (pick a ha) else 0
    refine ⟨(answers u v k).map (fun a => response u v (rep a)), List.length_map _, ?_⟩
    intro x hx
    have ha : tests (response u v x) ∈ answers u v k :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hs := Classical.choose_spec (pick _ ha)
    apply List.mem_map.mpr
    refine ⟨_,ha,?_⟩
    simp only [rep,dite_eq_left ha]
    exact (complete g (in_range hs.1) (in_range hx)).mp hs.2
  · rintro n ⟨fs,rfl,hfs⟩
    have sub : answers u v k ⊆ fs.map tests := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := pick a ha
      exact List.mem_map.mpr ⟨_,hfs x hx,rfl⟩
    simpa using hd.length_le_of_subset sub

def Optimal (u v k n : Nat) := Covers u v k n ∧ ∀ m, Covers u v k m → n ≤ m

private theorem stable (h : histories u v (n+1) = histories u v n) (hk : n ≤ k) :
    histories u v k = histories u v n := by
  induction k with
  | zero => rw [show n = 0 by omega]
  | succ k ih =>
    by_cases he : n = k+1
    · rw [he]
    rw [histories, ih (by omega)]
    exact h

def cost14 (k : Nat) := if k = 0 then 12 else if k = 1 then 10 else if k = 2 then 8 else 7

theorem optimal14 (k : Nat) : Optimal 1 4 k (cost14 k) := by
  have h : histories 1 4 k = histories 1 4 (min k 3) := by
    by_cases hk : 3 ≤ k
    · rw [Nat.min_eq_right hk]
      exact stable (by decide +kernel) hk
    rw [Nat.min_eq_left (by omega : k ≤ 3)]
  have check : ∀ i : Fin 4, (answers 1 4 i.val).Nodup ∧
      (answers 1 4 i.val).length = cost14 i.val := by decide +kernel
  have hc := check ⟨min k 3,by omega⟩
  have eq : answers 1 4 k = answers 1 4 (min k 3) := by unfold answers; rw [h]
  have he : (answers 1 4 k).length = cost14 k := by
    rw [eq]
    apply hc.2.trans
    change cost14 (min k 3) = cost14 k
    unfold cost14
    repeat' first | omega | split
  rw [← he]
  exact precise SevenPhase.row (by rw [eq]; exact hc.1)

theorem optimal23 (k : Nat) : Optimal 2 3 k 5 := by
  have h : histories 2 3 k = histories 2 3 (min k 1) := by
    by_cases hk : 1 ≤ k
    · rw [Nat.min_eq_right hk]
      exact stable (by decide +kernel) hk
    rw [Nat.min_eq_left (by omega : k ≤ 1)]
  have check : ∀ i : Fin 2, (answers 2 3 i.val).Nodup ∧
      (answers 2 3 i.val).length = 5 := by decide +kernel
  have hc := check ⟨min k 1,by omega⟩
  have eq : answers 2 3 k = answers 2 3 (min k 1) := by unfold answers; rw [h]
  have he : (answers 2 3 k).length = 5 := by rw [eq]; exact hc.2
  rw [← he]
  exact precise (.inr ⟨rfl,rfl⟩) (by rw [eq]; exact hc.1)

/-! ## Identifying the two quotients and the shortest test horizons -/

/-- On valid windows the seven-state code is precisely future equivalence. -/
theorem seven_exact (hx : x < 16) (hy : y < 16)
    (vx : SevenPhase.valid x) (vy : SevenPhase.valid y) :
    response 1 4 x = response 1 4 y ↔ SevenPhase.label x = SevenPhase.label y := by
  rw [← complete SevenPhase.row hx hy]
  have h : ∀ a b : Fin 16, SevenPhase.valid a.val → SevenPhase.valid b.val →
      (tests (response 1 4 a.val) = tests (response 1 4 b.val) ↔
        SevenPhase.label a.val = SevenPhase.label b.val) := by decide +kernel
  exact h ⟨x,hx⟩ ⟨y,hy⟩ vx vy

/-- At any common residue the five-phase code is precisely future equivalence. -/
theorem five_exact (hx : x < 8) (hy : y < 8) (r : Triples.Tag) :
    response 2 3 x = response 2 3 y ↔
    Triples.phase r (x.testBit 2) (x.testBit 1) (x.testBit 0) =
    Triples.phase r (y.testBit 2) (y.testBit 1) (y.testBit 0) := by
  rw [← complete (.inr ⟨rfl,rfl⟩) hx hy]
  have h : ∀ a b : Fin 8, ∀ r : Triples.Tag,
      (tests (response 2 3 a.val) = tests (response 2 3 b.val) ↔
        Triples.phase r (a.val.testBit 2) (a.val.testBit 1) (a.val.testBit 0) =
        Triples.phase r (b.val.testBit 2) (b.val.testBit 1) (b.val.testBit 0)) := by
    decide +kernel
  exact h ⟨x,hx⟩ ⟨y,hy⟩ r

def Through (u v x y d : Nat) : Prop :=
  ∀ w : List Bool, w.length ≤ d → response u v x w = response u v y w

theorem four_suffices (hx : x < 16) (hy : y < 16) (h : Through 1 4 x y 4) :
    response 1 4 x = response 1 4 y := by
  apply (complete SevenPhase.row hx hy).mp
  unfold tests
  simp only [h [false] (by decide), h [false,true] (by decide),
    h [false,true,false] (by decide), h [false,true,false,false] (by decide),
    h [true] (by decide), h [true,false] (by decide),
    h [true,false,true] (by decide), h [true,false,true,false] (by decide)]

theorem three_insufficient :
    Through 1 4 1 8 3 ∧ response 1 4 1 ≠ response 1 4 8 := by
  constructor
  · intro w hw
    match w with
    | [] => rfl
    | [b] => cases b <;> rfl
    | [b,c] => cases b <;> cases c <;> rfl
    | [b,c,d] => cases b <;> cases c <;> cases d <;> rfl
    | _::_::_::_::_ => simp at hw
  · intro he
    have h := congrFun he [true,false,true,false]
    exact (by decide : response 1 4 1 [true,false,true,false] ≠
      response 1 4 8 [true,false,true,false]) h

theorem three_suffices (hx : x < 8) (hy : y < 8) (h : Through 2 3 x y 3) :
    response 2 3 x = response 2 3 y := by
  apply (complete (.inr ⟨rfl,rfl⟩) hx hy).mp
  have hc : ∀ a b : Fin 8,
      response 2 3 a.val [false] = response 2 3 b.val [false] →
      response 2 3 a.val [false,false] = response 2 3 b.val [false,false] →
      response 2 3 a.val [false,false,false] = response 2 3 b.val [false,false,false] →
      tests (response 2 3 a.val) = tests (response 2 3 b.val) := by decide +kernel
  exact hc ⟨x,hx⟩ ⟨y,hy⟩ (h _ (by decide)) (h _ (by decide)) (h _ (by decide))

theorem two_insufficient :
    Through 2 3 2 3 2 ∧ response 2 3 2 ≠ response 2 3 3 := by
  constructor
  · intro w hw
    match w with
    | [] => rfl
    | [b] => cases b <;> rfl
    | [b,c] => cases b <;> cases c <;> rfl
    | _::_::_::_ => simp at hw
  · intro he
    have h := congrFun he [false,false,false]
    exact (by decide : response 2 3 2 [false,false,false] ≠ response 2 3 3 [false,false,false]) h

end IMark.Long.Prediction
