import IMark.Research.Turns14Height
import IMark.Research.SparseBounds
import IMark.Research.ZeroControl

/-!
# Exact path cost at the first game's certified endpoint

The long example has a short prefix of length 20. Its phase modulo
36 ensures the tightened backward implication always lands after that
prefix until the source is within one direct edge.
-/

namespace IMark.Long.Rank.Turns14

open Sparse

variable {a n r s m : Nat} {q : Nat → Bool}

private def attach (a : Nat) (q : Nat → Bool) (m : Nat) : Nat :=
  if a+4 ≤ m then
    mex (attach a q (m-4) :: attach a q (m-1) :: divValues 1 4 m)
  else if q m then 0 else 1
termination_by m

private theorem attach_follows (a : Nat) (q : Nat → Bool) :
    Follows 1 4 a (attach a q) := by
  intro t ht
  rw [attach,ite_eq_left ht]

private theorem attach_eq (hq : Tracks 1 4 a gate q) (t : Nat) :
    bit 0 (attach a q) t = q t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : a+4 ≤ t
    · rw [zero_tracks (attach_follows a q) t ht,hq t ht,ih (t-1) (by omega),
        ih (t-4) (by omega)]
    rw [bit,attach,ite_eq_right ht]
    cases q t <;> rfl

private theorem after_prefix (h : Jump 1 4 a n r) (hr : r ≤ 20)
    (ha : 8 ≤ a) (hp : a%36 = 6) (hm : a+20 ≤ m)
    (hq : Tracks 1 4 a gate q) (hs : q (a+3) = true)
    (hx : q m = true) (hy : real m = false) : Path (a+3) m := by
  induction m using Nat.strongRecOn with
  | ind t ih =>
    by_cases short : t ≤ a+60
    · refine .next .start ⟨by omega,by omega,(permits_iff (by omega) (by omega)).mpr ?_⟩
      intro p he hy'
      rw [Nat.add_sub_cancel] at he
      have e := h.split _ _ (attach_follows a p) (attach_follows a q)
        (by
          have x := (attach_eq he (a+3)).trans hy'
          have y := (attach_eq hq (a+3)).trans hs
          simp only [bit,decide_eq_true_eq] at x y
          exact iff_of_true x y) t (by omega)
      rw [← attach_eq he t]
      have y := (attach_eq hq t).trans hx
      simp only [bit,decide_eq_true_eq] at y ⊢
      exact e.mpr y
    obtain ⟨j,hj,lt,hx',f⟩ := nearby hq (by omega) (by omega) hx hy
    have bounds : a+20 ≤ j ∧ t ≤ j+57 := by
      unfold Check.reach at hj
      split at hj
      · omega
      split at hj <;> omega
    have hy' : real j = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have := f _ (reference _) e
      rw [hy] at this
      contradiction
    exact .next (ih _ lt bounds.1 hx' hy') ⟨lt,bounds.2,(permits_iff (by omega)
      (by omega)).mpr f⟩

theorem jump_path (h : Jump 1 4 a n r) (hr : r ≤ 20) (hn : 20 < n)
    (ha : 8 ≤ a) (hp : a%36 = 6) : Path (a+3) (a+(n-1)) := by
  have hg := guess_zero_legal game a
  have hs : guess 1 4 a 0 (a+3) = 0 := by rw [guess,ite_eq_right (by omega)]
  have ht := (h.profile.echo _ hg.1).mpr hs
  exact after_prefix h hr ha hp (by omega) (zero_tracks hg.1)
    (by simp [bit,hs]) (by simp [bit,ht]) (by simp [real,bit,h.nonzero])

theorem jump_source (h : Jump 1 4 a n r) (hr : r < n) (hs : 3 ≤ s)
    (path : Path s (a+(n-1))) : a+3 ≤ s := by
  have ha := h.profile.valid.2.2.1
  by_cases he : a+3 ≤ s
  · exact he
  have ht := guess_zero_legal game (s-3)
  have hx := path.transmit hs (zero_tracks ht.1)
    (by rw [bit,guess,ite_eq_right (by omega)]; rfl)
  have hd := h.earlier (b := s-3) (d := 0) (by omega) (by omega)
    ht.1 (real_follows (by decide) (by decide) 0) (a+(n-1)) (by omega)
  exact False.elim (h.nonzero (hd.mp (by simpa only [bit,decide_eq_true_eq] using hx)))

theorem jump_score (h : Jump 1 4 a n r) (hr : r ≤ 20) (hn : 20 < n)
    (ha : 8 ≤ a) (hp : a%36 = 6) : score (a+(n-1)) = n := by
  have lower := (jump_path h hr hn ha hp).cost (by omega) (by simp [real,bit,h.nonzero])
  obtain ⟨s,hs,path,_,eq⟩ := attained (show 0 < score (a+(n-1)) by omega)
  have := jump_source h (by omega) hs path
  omega

theorem million_path : Path 492988955489613 492988956761360 :=
  jump_path jump14 (by decide) (by decide) (by decide) (by decide)

theorem million_score : score 492988956761360 = 1271751 :=
  jump_score jump14 (by decide) (by decide) (by decide) (by decide)

theorem earliest_source (s : Nat) (hs : 3 ≤ s)
    (h : Path s 492988956761360) : 492988955489613 ≤ s :=
  jump_source jump14 (by decide) hs h

end IMark.Long.Rank.Turns14
