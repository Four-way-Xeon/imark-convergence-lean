import IMark.Research.RankTwo
import IMark.LongGenerate

/-!
# Sharpness of the two-tail bounds

A bit set to one means that the position has Grundy value zero. Seeds
are listed from left to right, with the first bit at the lowest heap.

* {1,4}, start 38,815,330. Seeds 0000, 0010, 0011 produce windows
  1001, 0001, 1010 at offset 34.
* {2,3}, start 439,758. Seeds 000, 010, 001 produce windows
  000, 110, 010 at offset 26.

The existing block checker verifies the true division inputs. The short
replay below permits mixed seeds. No generated data are trusted.
-/

namespace IMark.Long.Rank

open Blocks

variable {u v a k c i s x y z L : Nat} {p : Plane}

/-- The restriction of `TwoTails` to the paper's legal seeds. -/
def TwoLegalTails (u v c : Nat) : Prop :=
  ∀ a f g h, Legal u v a f → Legal u v a g → Legal u v a h →
    ZeroTail f g (a+c) ∨ ZeroTail f h (a+c) ∨ ZeroTail g h (a+c)

theorem TwoTails.legal (h : TwoTails u v c) : TwoLegalTails u v c :=
  fun a f g t hf hg ht => h a f g t hf.1 hg.1 ht.1

theorem TwoTails.mono (h : TwoTails u v c) (hc : c ≤ k) : TwoTails u v k := by
  intro a f g t hf hg ht
  have later {f g} (e : ZeroTail f g (a+c)) : ZeroTail f g (a+k) :=
    fun n hn => e n (by omega)
  rcases h a f g t hf hg ht with e | e | e
  · exact Or.inl (later e)
  · exact Or.inr (Or.inl (later e))
  · exact Or.inr (Or.inr (later e))

private def seed (a s m : Nat) := if s.testBit (m-a) then 0 else 1

private def mixed (u v a s m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a + v ≤ m then
    mex (mixed u v a s (m-v) :: mixed u v a s (m-u) :: divValues u v m)
  else seed a s m
termination_by m
decreasing_by all_goals omega

private theorem legal (g : Star u v) (ha : v ≤ a) (s : Nat) :
    Legal u v a (mixed u v a s) := by
  have hg := g.pos
  constructor
  · intro n hn
    rw [mixed, ite_eq_left ⟨hg.1, hg.2, hn⟩]
  · intro n hn hn'
    rw [mixed, ite_eq_right (by omega)]
    simp only [moves, ite_eq_left (by omega : 0 < v ∧ v ≤ n), List.length_cons]
    unfold seed
    split <;> omega

private theorem first (g : Star u v) (a s : Nat) :
    frame u (bit 0 (mixed u v a s)) a = frame u (bit 0 (seed a s)) a := by
  have e (n : Nat) (hn : n < a+v) : mixed u v a s n = seed a s n := by
    rw [mixed, ite_eq_right (by omega)]
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [frame, ↓reduceIte, bit, e a (by omega), e (a+1) (by omega),
      e (a+2) (by omega), e (a+3) (by omega)]
  · simp only [frame, ite_eq_right (by decide : ¬ 2 = 1), bit,
      e a (by omega), e (a+1) (by omega), e (a+2) (by omega)]

private def replay (u v a s ds : Nat) : Nat → Nat
  | 0 => frame u (bit 0 (seed a s)) a
  | i+1 => step u v (ds.testBit (i+v)) (replay u v a s ds i)

private theorem replay_eq (g : Star u v) (ha : v ≤ a)
    (hw : k+v ≤ width) (hm : a+k+v ≤ 2 * (width * L))
    (h : prefixOK u v L p = true) (s : Nat) (hi : i ≤ k) :
    replay u v a s (read (divide p) a) i = frame u (bit 0 (mixed u v a s)) (a+i) := by
  induction i with
  | zero => exact (first g a s).symm
  | succ i ih =>
    rw [replay, ih (by omega), Nat.add_succ,
      (zero_tracks (legal g ha s).1).slide g (by omega)]
    have he := read_divisions g.pos.1 g.pos.2 (by omega) h
      (show i+v < width by omega) (by omega : a+(i+v) < 2 * (width * L))
    have hbit : (read (divide p) a).testBit (i+v) = block u v 0 (a+i+v) := by
      apply Bool.eq_iff_iff.mpr
      rw [block, decide_eq_true_eq, he, Nat.add_assoc]
      simp
    rw [hbit]

private theorem equal_frames {f h : Nat → Nat}
    (hc : c ≤ k) (e : ZeroTail f h (a+c)) :
    frame u (bit 0 f) (a+k) = frame u (bit 0 h) (a+k) := by
  have he (n : Nat) (hn : a+k ≤ n) : bit 0 f n = bit 0 h n := by
    apply Bool.eq_iff_iff.mpr
    simpa [bit] using e n (by omega)
  unfold frame
  rw [he (a+k) (by omega), he (a+k+1) (by omega),
    he (a+k+2) (by omega), he (a+k+3) (by omega)]

private def test (u v a k x y z L : Nat) (p : Plane) : Bool :=
  let f := fun s => replay u v a s (read (divide p) a) k
  prefixOK u v L p && f x != f y && f x != f z && f y != f z

private theorem obstruction (g : Star u v) (ha : v ≤ a)
    (hw : k+v ≤ width) (hm : a+k+v ≤ 2 * (width * L))
    (d : List Nat × Nat × Nat)
    (ht : test u v a k x y z L (fun j => d.1[j]?.getD 0) = true) :
    ∀ c, TwoLegalTails u v c → k+1 ≤ c := by
  intro c h
  by_cases hc : c ≤ k
  · simp only [test, Bool.and_eq_true, bne_iff_ne] at ht
    obtain ⟨⟨⟨hp, hxy⟩, hxz⟩, hyz⟩ := ht
    have ee := fun s => replay_eq g ha hw hm hp s (Nat.le_refl k)
    rw [ee, ee] at hxy hxz hyz
    rcases h a _ _ _ (legal g ha x) (legal g ha y) (legal g ha z) with e | e | e
    · exact False.elim (hxy (equal_frames (u := u) hc e))
    · exact False.elim (hxz (equal_frames (u := u) hc e))
    · exact False.elim (hyz (equal_frames (u := u) hc e))
  omega

theorem rank14_lower : ∀ c, TwoLegalTails 1 4 c → 35 ≤ c := by
  apply obstruction (u := 1) (v := 4) (a := 38815330) (k := 34) (L := 395)
    (x := 0) (y := 4) (z := 12) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
    (witness% 1 4 from 38815330 length 38)
  decide +kernel

theorem rank23_lower : ∀ c, TwoLegalTails 2 3 c → 27 ≤ c := by
  apply obstruction (u := 2) (v := 3) (a := 439758) (k := 26) (L := 5)
    (x := 0) (y := 2) (z := 4) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
    (witness% 2 3 from 439758 length 29)
  decide +kernel

theorem rank14_iff : TwoLegalTails 1 4 c ↔ 35 ≤ c :=
  ⟨rank14_lower c, fun h => (rank14.mono h).legal⟩

theorem rank23_iff : TwoLegalTails 2 3 c ↔ 27 ≤ c :=
  ⟨rank23_lower c, fun h => (rank23.mono h).legal⟩

end IMark.Long.Rank
