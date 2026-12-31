import IMark.Research.TurnsGame
import IMark.Research.SparseJump
import IMark.Research.ZeroControl

/-!
# A single changed seed and an exact height

The Boolean seeds 000 and 001 are written chronologically. An extra
true bit in the latter trace has an ancestry path all the way back to
the last seed. The first four updates require a separate argument.
-/

namespace IMark.Long.Rank.Turns

open Sparse

variable {a s t n r i x : Nat} {B p q : Nat → Bool}

theorem pair_path (hp : Tracks 2 3 a B p) (hq : Tracks 2 3 a B q)
    (hp₀ : p a = false) (hp₁ : p (a+1) = false)
    (hq₀ : q a = false) (hq₁ : q (a+1) = false) (hq₂ : q (a+2) = true)
    (ha : a ≤ t) (hx : q t = true) (hy : p t = false) :
    Path 2 3 B (a+2) t := by
  induction t using Nat.strongRecOn with
  | ind m ih =>
    by_cases large : a+7 ≤ m
    · rcases (linear family23 hq (by omega)).mp hx with hb | ⟨j,edge,hj⟩
      · have e := (linear family23 hp (by omega : a+3+2*2 ≤ m)).mpr (.inl hb)
        rw [hy] at e
        contradiction
      have := edge.range family23
      have ge : a+2 ≤ j := by
        by_cases e : j = a+1
        · rw [e,hq₁] at hj
          contradiction
        omega
      have hne : p j = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        have e := edge.transmit (by decide) (by decide) hp (by omega) he
        rw [hy] at e
        contradiction
      exact .next (ih _ (by omega) (by omega) hj hne) edge
    have eq : m = a ∨ m = a+1 ∨ m = a+2 ∨ m = a+3 ∨
        m = a+4 ∨ m = a+5 ∨ m = a+6 := by omega
    rcases eq with e|e|e|e|e|e|e <;> subst m
    · rw [hq₀] at hx; contradiction
    · rw [hq₁] at hx; contradiction
    · exact .start
    · rw [hq _ (by omega), show a+3-2 = a+1 by omega, Nat.add_sub_cancel,hq₀,hq₁] at hx
      rw [hp _ (by omega), show a+3-2 = a+1 by omega, Nat.add_sub_cancel,hp₀,hp₁] at hy
      rw [hx] at hy
      contradiction
    · rw [hq _ (by omega),show a+4-2 = a+2 by omega,hq₂] at hx
      simp at hx
    · rw [hq _ (by omega),show a+5-3 = a+2 by omega,hq₂] at hx
      simp at hx
    · rw [hq _ (by omega),show a+6-3 = a+3 by omega,hq (a+3) (by omega),
        show a+3-2 = a+1 by omega,Nat.add_sub_cancel,hq₀,hq₁] at hx
      simp at hx
      exact .next .start ⟨hx.1.1,.inr (.inl ⟨by omega,by decide,
        by rw [show a+6-3 = a+3 by omega]; exact hx.2⟩)⟩

abbrev seeded (a x : Nat) := bit 0 (trial 2 3 a x)

theorem seeded_at (hi : i < 3) :
    seeded a x (a+i) = x.testBit i := by
  rw [seeded,bit,trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  cases x.testBit i <;> rfl

theorem seeded_track (ha : 3 ≤ a) (x : Nat) : Tracks 2 3 a gate23 (seeded a x) :=
  zero_tracks (trial_legal (by decide) (by decide) ha x).1

theorem seeded_path (ha : 3 ≤ a) (ht : a ≤ t)
    (hx : seeded a 4 t = true) (hy : seeded a 0 t = false) :
    Path 2 3 gate23 (a+2) t := by
  apply pair_path (seeded_track ha 0) (seeded_track ha 4) _ _ _ _ _ ht hx hy
  all_goals first
    | rw [seeded_at (by decide)]; rfl
    | exact seeded_at (a := a) (i := 0) (by decide)

theorem seeded_iff (ha : 3 ≤ a) (ht : a ≤ t) (hy : seeded a 0 t = false) :
    seeded a 4 t = true ↔ Path 2 3 gate23 (a+2) t := by
  refine ⟨fun hx => seeded_path ha ht hx hy,fun path => ?_⟩
  exact path.transmit family23 (seeded_track ha 4) (by omega)
    (seeded_at (i := 2) (by decide))

/-- A certified readout of the final seed at a later position
necessarily has a directed path joining those exact endpoints. -/
theorem profile_path (h : Profile 2 3 a n) :
    Path 2 3 gate23 (a+2) (a+(n-1)) := by
  have ha := h.valid.2.2.1
  have read (x : Nat) : seeded a x (a+(n-1)) = x.testBit 2 := by
    rw [← seeded_at (a := a) (by decide)]
    have he := h.echo _ (trial_legal (by decide) (by decide) ha x).1
    apply Bool.eq_iff_iff.mpr
    simpa only [seeded,bit,decide_eq_true_eq] using he
  exact seeded_path ha (by omega) (read 4) (read 0)

/-- An earlier source reaching the same terminal position would let an
earlier guess make a zero there, contrary to the preceding reset. -/
theorem jump_score (h : Jump 2 3 a n r) (hr : r < n) :
    score23 (a+(n-1)) = n := by
  have ha := h.profile.valid.2.2.1
  have hlow := (profile_path h.profile).cost family23
    (Transfer.Local23.Bridge.real_tracks 0 0) (by omega)
    (by simp [bit,Transfer.Local23.Bridge.G,h.nonzero])
  change a+(n-1)+3 ≤ a+2+score23 (a+(n-1)) at hlow
  obtain ⟨k,hk,path,_,eq⟩ := attained family23
    (show 0 < score23 (a+(n-1)) by omega)
  change k+score23 (a+(n-1)) = a+(n-1)+3 at eq
  by_cases he : n < score23 (a+(n-1))
  · have gt := guess_zero_legal Transfer.Local23.Bridge.star23 (k-2)
    have hz := path.transmit family23 (zero_tracks gt.1) (by omega)
      (by rw [bit,guess,ite_eq_right (by omega)]; rfl)
    have hd := h.earlier (b := k-2) (d := 0) (by omega) (by omega)
      gt.1 (real_follows (by decide) (by decide) 0) (a+(n-1)) (by omega)
    exact False.elim (h.nonzero (hd.mp (by simpa only [bit,decide_eq_true_eq] using hz)))
  omega

theorem jump_source (h : Jump 2 3 a n r) (hr : r < n) (hs : 2 ≤ s)
    (path : Path 2 3 gate23 s (a+(n-1))) : a+2 ≤ s := by
  have e := path.cost family23 (Transfer.Local23.Bridge.real_tracks 0 0) (by omega)
    (by simp [bit,Transfer.Local23.Bridge.G,h.nonzero])
  change a+(n-1)+3 ≤ s+score23 (a+(n-1)) at e
  rw [jump_score h hr] at e
  omega

end IMark.Long.Rank.Turns
