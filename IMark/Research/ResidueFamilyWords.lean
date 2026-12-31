import IMark.Research.ResidueFamilyLocal

/-!
# Verifier for individual blocking words

A word is a pair of its length and a binary numeral, oldest letter on
the left. We reuse the affine probes of `ResidueFamilyLocal`, now with
every letter specified. When two choices remain, a proof can split into
two branches. Each branch is checked under its own additional zero.

The verifier takes no information about a candidate solution beyond
the list of probes. Every implication is proved below.
-/

namespace IMark.Long.Triples.Words

open Rank GapCheck

abbrev Code := Nat × Nat

def digit (w : Code) (i : Nat) : Bool := w.2.testBit (w.1-1-i)

/-- The actual zero-division word has the specified factor at `a`. -/
def SpellsFor (u v a : Nat) (w : Code) : Prop :=
  ∀ i, i < w.1 → block u v 0 (a+i) = digit w i

abbrev Spells := SpellsFor 2 3

namespace Verify

variable {u v : Nat}
variable {w : Code} {A p : Point} {k d : Nat} {zs queries : List Point}

private def inside (A : Point) (w : Code) (p : Point) : Bool :=
  p.2 == A.2 && A.1 ≤ p.1 && p.1 < A.1+w.1

private def active (A : Point) (w : Code) (p : Point) : Bool :=
  inside A w p && digit w (p.1-A.1)

private def banned (A : Point) (w : Code) (p : Point) : Bool :=
  inside A w p && !digit w (p.1-A.1)

private theorem read (h : SpellsFor u v (atHeap A k) w) (hi : inside A w p = true) :
    block u v 0 (atHeap p k) = digit w (p.1-A.1) ∧ atHeap A k ≤ atHeap p k := by
  simp only [inside, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
  obtain ⟨⟨hs,hl⟩,hr⟩ := hi
  have he : atHeap p k = atHeap A k + (p.1-A.1) := by
    unfold atHeap
    rw [hs]
    omega
  rw [he]
  exact ⟨h _ (by omega), by omega⟩

private theorem blockFor (m : Nat) : block u v 0 m = true ↔ 0 ∈ divValues u v m := by
  simp [block]

private theorem not_banned (h : SpellsFor u v (atHeap A k) w) (ha : 0 < atHeap A k)
    (hd : d = 2 ∨ d = 3) (hz : value u v (atHeap p k) = 0)
    (hb : banned A w (times p d) = true) : False := by
  obtain ⟨hi,he⟩ := Bool.and_eq_true_iff.mp hb
  have hg := read h hi
  rw [times_at] at hg
  have hp : 0 < atHeap p k := by rcases hd with rfl | rfl <;> omega
  have hn : block u v 0 (d * atHeap p k) = true := by
    apply (blockFor _).mpr
    apply List.mem_map.mpr
    exact ⟨_, mem_divisions.mpr ⟨d, by simpa using hd, by omega, Nat.mul_pos (by omega) hp,
      Nat.dvd_mul_right _ _, Nat.mul_div_cancel_left _ (by omega)⟩, hz⟩
  rw [hg.1] at hn
  simp [hn] at he

private def valid (v : Nat) (A : Point) (w : Code) (p : Point) : Bool :=
  decide (6 ∣ p.2) && (active A w p || decide (v ≤ p.1))

private def keep (u v : Nat) (A : Point) (w : Code) (zs : List Point) (p : Point) : Bool :=
  !(banned A w (times p 2) || banned A w (times p 3) ||
    zs.any fun q => edgeFor u v p q || edgeFor u v q p)

private def options (u v : Nat) (A : Point) (w : Code) (zs : List Point) (p : Point) : List Point :=
  (if active A w p then offered p else coverFor u v p).filter (keep u v A w zs)

private def Marked (u v k : Nat) (zs : List Point) := ∀ p ∈ zs, value u v (atHeap p k) = 0

private theorem Marked.more (h : Marked u v k zs) (hz : value u v (atHeap p k) = 0) : Marked u v k (p::zs) :=
  List.forall_mem_cons.mpr ⟨hz,h⟩

private theorem available (hu : 0 < u) (hv' : u < v) (h : SpellsFor u v (atHeap A k) w) (ha : 0 < atHeap A k)
    (hs : Marked u v k zs) (hv : valid v A w p = true) :
    ∃ q ∈ options u v A w zs p, value u v (atHeap q k) = 0 := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
  have ho : ∃ q ∈ (if active A w p then offered p else coverFor u v p), value u v (atHeap q k) = 0 := by
    split
    · rename_i he
      obtain ⟨hi,hd⟩ := Bool.and_eq_true_iff.mp he
      exact offeredFor_sound hv.1 ((blockFor _).mp ((read h hi).1.trans hd))
    · rename_i he
      exact coverFor_sound hu hv' k hv.1 (hv.2.resolve_left he)
  obtain ⟨q,hq,hz⟩ := ho
  refine ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,hz⟩
  rw [keep, Bool.not_eq_true', Bool.eq_false_iff]
  intro he
  simp only [Bool.or_eq_true, List.any_eq_true] at he
  rcases he with (hb|hb) | ⟨s,hs',e|e⟩
  · exact not_banned h ha (.inl rfl) hz hb
  · exact not_banned h ha (.inr rfl) hz hb
  · exact edgeFor_sound hu hv' e hz (hs _ hs')
  · exact edgeFor_sound hu hv' e (hs _ hs') hz

/-- An empty list of options proves a contradiction. A singleton marks
one zero. Other probes, including invalid ones, are ignored. -/
private def walk (u v : Nat) (A : Point) (w : Code) : List Point → List Point → Option (List Point)
  | zs, [] => some zs
  | zs, p::rest =>
    if valid v A w p then
      match options u v A w zs p with
      | [] => none
      | [q] => walk u v A w (q::zs) rest
      | _ => walk u v A w zs rest
    else walk u v A w zs rest

private theorem walked (hu : 0 < u) (hv' : u < v) (h : SpellsFor u v (atHeap A k) w) (ha : 0 < atHeap A k)
    (hs : Marked u v k zs) (queries : List Point) :
    ∃ out, walk u v A w zs queries = some out ∧ Marked u v k out := by
  induction queries generalizing zs with
  | nil => exact ⟨_,rfl,hs⟩
  | cons p rest ih =>
    rw [walk]
    split
    · rename_i hv
      obtain ⟨q,hq,hz⟩ := available hu hv' h ha hs hv
      split
      · rename_i he
        rw [he] at hq
        contradiction
      · rename_i q' he
        rw [he,List.mem_singleton] at hq
        subst q'
        exact ih (hs.more hz)
      · exact ih hs
    · exact ih hs

inductive Proof
  | close (queries : List Point)
  | fork (queries : List Point) (atPoint : Point) (left right : Proof)

def acceptsFor (u v : Nat) (A : Point) (w : Code) : List Point → Proof → Bool
  | zs, .close qs => (walk u v A w zs qs).isNone
  | zs, .fork qs p left right =>
    match walk u v A w zs qs with
    | none => true
    | some more =>
      valid v A w p &&
      match options u v A w more p with
      | [a,b] => acceptsFor u v A w (a::more) left && acceptsFor u v A w (b::more) right
      | _ => false

private theorem refute (hu : 0 < u) (hv' : u < v) (h : SpellsFor u v (atHeap A k) w) (ha : 0 < atHeap A k)
    (hs : Marked u v k zs) (proof : Proof) (hc : acceptsFor u v A w zs proof = true) : False := by
  induction proof generalizing zs with
  | close qs =>
    obtain ⟨out,he,_⟩ := walked hu hv' h ha hs qs
    simp [acceptsFor, he] at hc
  | fork qs p left right ihl ihr =>
    obtain ⟨out,he,hm⟩ := walked hu hv' h ha hs qs
    rw [acceptsFor, he] at hc
    obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨q,hq,hz⟩ := available hu hv' h ha hm hv
    split at hc
    · rename_i a b he'
      rw [he', List.mem_cons, List.mem_singleton] at hq
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
      rcases hq with rfl | rfl
      · exact ihl (hm.more hz) hl
      · exact ihr (hm.more hz) hr
    · contradiction

theorem impossibleFor (hu : 0 < u) (hv : u < v) (h : SpellsFor u v (atHeap A k) w) (ha : 0 < atHeap A k)
    {proof : Proof} (hc : acceptsFor u v A w [] proof = true) : False :=
  refute hu hv h ha (fun _ h => by contradiction) proof hc

abbrev accepts := acceptsFor 2 3

theorem impossible (h : Spells (atHeap A k) w) (ha : 0 < atHeap A k)
    {proof : Proof} (hc : accepts A w [] proof = true) : False :=
  impossibleFor (by decide : 0 < 2) (by decide : 2 < 3) h ha hc

end Verify

/-- All candidate minimal patterns that turn out to be impossible. -/
def absent : List Code :=
  [(8,0b11000001), (8,0b10000011), (8,0b11000011),
   (10,0b1100001001), (12,0b100010000001), (12,0b100010000101),
   (13,0b1100001000001), (13,0b1000001000011), (13,0b1100001000011),
   (14,0b10001000000001), (14,0b10000000010001), (14,0b10001000010001),
   (15,0b110000000000001), (15,0b110000100000001), (15,0b100000000001001),
   (15,0b110000000001001), (15,0b100000100001001), (15,0b110000100001001),
   (17,0b10001000000000001), (17,0b10000000010000001), (17,0b10001000010000001),
   (17,0b10000000000000101), (17,0b10000000010000101), (17,0b10001000010000101)]

namespace Verify

private def common (r : Nat) : Proof :=
  let x := r/2
  let y := r/3
  .close [(r,36),(r+1,36),(r+4,36),(r+6,36),(r+7,36),(r+9,36),
    (r+11,36),(r+13,36),(r+14,36),(r+16,36),
    (x+4,18),(x+5,18),(x+6,18),(x+7,18),(y+5,12),(r,36)]

def exceptional (r : Nat) (w : Code) : Bool :=
  (r == 32 && w == (15,0b110000000000001)) ||
  (r == 30 && w == (17,0b10001000000000001)) ||
  (r == 32 && w == (17,0b10000000000000101))

set_option maxHeartbeats 6000000 in
private theorem standard : ∀ r : Fin 36, absent.all (fun w =>
    exceptional r.val w || accepts (r.val,36) w [] (common r.val)) = true := by
  decide +kernel

theorem must_be_exceptional {a : Nat} {w : Code} (ha : 0 < a) (hw : w ∈ absent)
    (hs : Spells a w) : exceptional (a%36) w = true := by
  have hp := List.all_eq_true.mp (standard ⟨a%36,by omega⟩) _ hw
  rcases Bool.or_eq_true_iff.mp hp with h|h
  · exact h
  · have he : a = atHeap (a%36,36) (a/36) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact False.elim (impossible hs ha h)

end Verify

end IMark.Long.Triples.Words
