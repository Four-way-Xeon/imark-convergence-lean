import IMark.Research.ResidueFamilyFour

/-!
# Exhausting possible minimal reset words for steps 1 and 4

The root word is supplied by two true quotient streams. For each stream
the search retains every reachable seven-state history and partitions
the next set by the output bit. A division block in a stream is allowed
only on a multiple of two or three. This is a relaxation.

For each prefix the search also stores its image of the seven states
and the image when the first letter is deleted. Equal images, or a reset
before the last letter, contradict minimality. A finite verified tree
therefore gives a list containing every actual minimal reset.
-/

namespace IMark.Long.SevenPhase.Search

open Rank

variable {a b m n k L s t u v r d : Nat}

private def sources (r d s : Nat) : List (Bool × Nat) :=
  if r%d = 0 then
    let free := image s false
    let all := if r%(2*d) = 0 ∨ r%(3*d) = 0 then free ||| image s true else free
    [(false,all &&& 109), (true,all &&& 18)]
  else [(false,s)]

private def Holds (s : Nat) (x : State) : Prop := s < 128 ∧ s.testBit x.val = true

private theorem Holds.positive {x : State} (hs : Holds s x) : s ≠ 0 := by
  intro he
  have := hs.2
  simp [he] at this

private theorem branch {x : State} {h : Bool} (hs : Holds s x) (hr : r%d = 0)
    (he : h = true → r%(2*d) = 0 ∨ r%(3*d) = 0) :
    ∃ y ∈ sources r d s, y.1 = bitNow (next x h) ∧ Holds y.2 (next x h) := by
  let z := next x h
  let mask := if r%(2*d) = 0 ∨ r%(3*d) = 0 then
    image s false ||| image s true else image s false
  have hm : mask.testBit z.val = true := by
    have hy : (image s h).testBit z.val = true :=
      (image_mem hs.1 h z).mpr ⟨x,hs.2,rfl⟩
    unfold mask
    split
    · rw [Nat.testBit_or, Bool.or_eq_true]
      cases h <;> first | exact .inl hy | exact .inr hy
    · rename_i hn
      cases h
      · exact hy
      · exact False.elim (hn (he rfl))
  have tags : ∀ t : State,
      (bitNow t = true → (18 : Nat).testBit t.val = true) ∧
      (bitNow t = false → (109 : Nat).testBit t.val = true) := by decide +kernel
  rw [sources, ite_eq_left hr]
  by_cases hh : bitNow z = true
  · refine ⟨(true,mask &&& 18),List.mem_cons_of_mem _ List.mem_cons_self,hh.symm,?_,?_⟩
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 18 < 128)
    · exact (Nat.testBit_and ..).trans (by rw [hm, (tags z).1 hh]; rfl)
  · have hf := Bool.eq_false_iff.mpr hh
    refine ⟨(false,mask &&& 109),List.mem_cons_self,hf.symm,?_,?_⟩
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 109 < 128)
    · exact (Nat.testBit_and ..).trans (by rw [hm, (tags z).2 hf]; rfl)

private abbrev realBit := bit 0 (value 1 4)

private def sourceBit (d m : Nat) := decide (d ∣ m) && realBit (m/d)

private def past (d m : Nat) := state realBit ((m+d-1)/d-4)

private theorem input_eq (hm : 0 < m) : input m = (sourceBit 2 m || sourceBit 3 m) := by
  apply Bool.eq_iff_iff.mpr
  rw [input, block, decide_eq_true_eq]
  simp only [sourceBit, realBit, bit, divValues, List.mem_map,
    mem_divisions, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨q,⟨d,hd,_,_,h,rfl⟩,he⟩)
    · omega
    · rcases hd with rfl | rfl
      · exact .inl ⟨h,he⟩
      · exact .inr ⟨h,he⟩
  · rintro (⟨h,he⟩ | ⟨h,he⟩)
    · exact .inr ⟨_,⟨2,.inl rfl,by decide,hm,h,rfl⟩,he⟩
    · exact .inr ⟨_,⟨3,.inr rfl,by decide,hm,h,rfl⟩,he⟩

private theorem follows_source (hd : d = 2 ∨ d = 3) (hm : 21 ≤ m)
    (hr : r%36 = m%36) (hs : Holds s (past d m)) :
    ∃ y ∈ sources r d s, y.1 = sourceBit d m ∧ Holds y.2 (past d (m+1)) := by
  by_cases hx : d ∣ m
  · let j := (m+d-1)/d-4
    have hj : 3 ≤ j := by unfold j; rcases hd with rfl|rfl <;> omega
    have he : j+4 = m/d := by unfold j; rcases hd with rfl|rfl <;> omega
    have ht := zero_tracks (real_follows (u := 1) (v := 4) (by decide) (by decide) 0)
    have hu : past d (m+1) = next (past d m) (input (m/d)) := by
      have hz := (step_eq ht (Nat.zero_le j) (valid_after ht hj)).2
      rw [he] at hz
      rw [past, show (m+1+d-1)/d-4 = j+1 by unfold j; rcases hd with rfl|rfl <;> omega]
      exact hz
    have hv : valid (frame 1 realBit (j+1)) := valid_after ht (by omega)
    have hv' : bitNow (past d (m+1)) = sourceBit d m := by
      rw [past, show (m+1+d-1)/d-4 = j+1 by unfold j; rcases hd with rfl|rfl <;> omega,
        last_eq hv, show j+1+3 = m/d by omega]
      simp [sourceBit, hx]
    rw [← hv',hu]
    apply branch hs (by rcases hd with rfl|rfl <;> omega)
    intro hb
    rw [input_eq (by rcases hd with rfl|rfl <;> omega)] at hb
    simp only [sourceBit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hd with rfl|rfl <;> omega
  · have hu : past d (m+1) = past d m := by
      unfold past
      rw [show (m+1+d-1)/d-4 = (m+d-1)/d-4 by rcases hd with rfl|rfl <;> omega]
    rw [sources,ite_eq_right (show ¬ r%d = 0 by rcases hd with rfl|rfl <;> omega),hu]
    exact ⟨_,List.mem_cons_self,by simp [sourceBit,hx],hs⟩

/-- The word has length `k` and numeral `w`. The ordinary and shortened
images are `s` and `t`, and `u,v` denote the two possible-state sets. -/
def verify (accept : Nat → Code → Bool) (r : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, k, w, s, t, u, v =>
    (sources (r+k) 2 u).all fun p =>
    p.2 == 0 || (sources (r+k) 3 v).all fun q =>
    q.2 == 0 ||
    let h := p.1 || q.1
    let x := image s h
    let y := if k = 0 then 127 else image t h
    let z := (w <<< 1) ||| h.toNat
    x == y || if flat x then accept r (k+1,z)
      else verify accept r fuel (k+1) z x y p.2 q.2

def root (accept : Nat → Code → Bool) (r : Nat) := verify accept r 50 0 0 127 127 127 127

variable {accept : Nat → Code → Bool}

private theorem sound {fuel : Nat} (hm : 21 ≤ m) (hr : r = m%36) (h : Minimal input m L)
    (hk : k < L) (hu : Holds u (past 2 (m+k))) (hv : Holds v (past 3 (m+k)))
    (hc : verify accept r fuel k (encode input m k) (sweep input m 127 k)
      (sweep input (m+1) 127 (k-1)) u v = true) :
    accept r (word input m L) = true := by
  induction fuel generalizing k u v with
  | zero => simp [verify] at hc
  | succ fuel ih =>
    have hres : (r+k)%36 = (m+k)%36 := by omega
    obtain ⟨p,hp,he,hp'⟩ := follows_source (.inl rfl) (by omega) hres hu
    obtain ⟨q,hq,hf,hq'⟩ := follows_source (.inr rfl) (by omega) hres hv
    rw [verify, List.all_eq_true] at hc
    have hs := (Bool.or_eq_true_iff.mp (hc p hp)).resolve_left
      (fun hh => hp'.positive (beq_iff_eq.mp hh))
    have ht := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hs q hq)).resolve_left
      (fun hh => hq'.positive (beq_iff_eq.mp hh))
    simp only [he,hf,← input_eq (by omega : 0 < m+k)] at ht
    have hdrop : (if k = 0 then 127 else
        image (sweep input (m+1) 127 (k-1)) (input (m+k))) =
        sweep input (m+1) 127 k := by
      cases k with
      | zero => rfl
      | succ k => rw [ite_eq_right (by omega), Nat.add_sub_cancel, sweep,
          show m+1+k=m+(k+1) by omega]
    rw [hdrop,← sweep,← encode, Bool.or_eq_true, beq_iff_eq] at ht
    have hz := ht.resolve_left (h.separate hk)
    by_cases hlast : L = k+1
    · subst L
      rw [ite_eq_left (reset_iff_flat.mp h.1)] at hz
      exact hz
    · rw [h.continues (by omega : k+1 < L), ite_eq_right (by decide : ¬false = true)] at hz
      exact ih (k := k+1) (by omega) hp' hq' hz

theorem accepted (hm : 21 ≤ m) (h : Minimal input m L) (hr : root accept (m%36) = true) :
    accept (m%36) (word input m L) = true :=
  sound (fuel := 50) hm rfl h (k := 0) h.1.pos
    ⟨by decide,all_mem _⟩ ⟨by decide,all_mem _⟩ hr

end IMark.Long.SevenPhase.Search
