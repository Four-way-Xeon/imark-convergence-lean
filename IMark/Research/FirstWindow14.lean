import IMark.Research.FirstEvent14
import IMark.Research.Waves14

/-!
# Local half-scale rules from one high-weight interval

The exceptional residues at a multiple of five shrink to a single
possible class after using parity and the exact quotient edges. These
are local versions of the implications in `Transfer14Tail`. Every change
of scale is justified by `Zone.half` or `Zone.third`, with an explicit
budget for the surrounding indices.
-/

namespace IMark.Long.FirstEvent14

open Tracks OffsetGrid Waves14

variable {k n m r s x y : Nat}

private theorem move (h : Zone (5*n) r) (ha : n+s ≤ m+r) (hb : m+s ≤ n+r) :
    Zone (5*m) s := h.sub (by omega) (by omega) (by omega)

private theorem half (h : Zone (5*n) r) (he : 2 ∣ n) (hs : 2*s ≤ r) :
    Zone (5*(n/2)) s := h.half (by omega) hs

private theorem third (h : Zone (5*n) r) (he : 3 ∣ n) (hs : 3*s ≤ r) :
    Zone (5*(n/3)) s := h.third (by omega) hs

private theorem nz (h : Zone x r) (hs : 1 ≤ r) : value 1 4 x ≠ 0 :=
  weight_pos.mp (Nat.lt_of_lt_of_le hs (h.high x (by omega) (by omega) rfl))

private theorem doubled_ne (hx : 0 < x) (he : 2*x = y) (hz : value 1 4 x = 0) :
    value 1 4 y ≠ 0 := fun h => quotient_ne (Or.inl rfl) hx (he.symm ▸ h) hz

private theorem tripled_ne (hx : 0 < x) (he : 3*x = y) (hz : value 1 4 x = 0) :
    value 1 4 y ≠ 0 := fun h => quotient_ne (Or.inr rfl) hx (he.symm ▸ h) hz

theorem from_event (h : Zone (5*n) 24) (he : value 1 4 (5*n-2) = 0) :
    3 ∣ n ∧ value 1 4 (5*(n/3)-2) = 0 := by
  obtain ⟨hd,ht⟩ := (inheritance h).1 he
  unfold L at ht
  exact ⟨by omega, by rwa [show 5*(n/3) = 5*n/3 by omega]⟩

private theorem from_mirror (h : Zone (5*n) 24) (he : value 1 4 (5*n+2) = 0) :
    3 ∣ n-1 ∧ value 1 4 (5*((n-1)/3)+2) = 0 := by
  have := h.left
  obtain ⟨hd,ht⟩ := (inheritance h).2 he
  unfold R at ht
  exact ⟨by omega, by rwa [show 5*((n-1)/3) = (5*n-5)/3 by omega]⟩

private theorem event_mod (h : Zone (5*n) 224) (he : value 1 4 (5*n-2) = 0) :
    n%9 = 0 := by
  have t : 9 ∣ 5*n := left_residue (k := 2) h he
  omega

private theorem mirror_mod (h : Zone (5*n) 224) (he : value 1 4 (5*n+2) = 0) :
    n%9 = 4 := by
  have t : 9 ∣ 2*(5*n)+5 := right_residue (k := 2) h he
  omega

private theorem even_mirror (h : Zone (5*n) 900) (hd : 2 ∣ n) :
    value 1 4 (5*n+2) ≠ 0 := by
  intro hr
  have hn := h.left
  have hc := mirror_mod (h.trim (by decide)) hr
  have h₁ : Zone (5*(n/2)) 450 := half h hd (by decide)
  apply doubled_ne (x := 5*(n/2)+1) (by omega) (by omega) _ hr
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_, by rw [Nat.add_sub_cancel]; exact nz h₁ (by decide), ?_⟩
  · intro hz
    have ht := mirror_mod (move h₁ (m := n/2-1) (by omega) (by omega))
      (by rwa [show 5*(n/2-1)+2 = 5*(n/2)+1-4 by omega])
    omega
  · intro gate
    rcases gate_cases gate with ⟨he,hz⟩ | ⟨he,_⟩
    · have h₂ : Zone (5*(n/2+1)) 448 := move h₁ (by omega) (by omega)
      have ht := event_mod (half h₂ (by omega) (by decide))
        (by rwa [show 5*((n/2+1)/2)-2 = (5*(n/2)+1)/2 by omega])
      omega
    · omega

/-- The candidate mirror at 5n+2 cannot occur, even when n is odd. -/
theorem no_mirror (h : Zone (5*n) 2800) : value 1 4 (5*n+2) ≠ 0 := by
  intro hr
  by_cases he : 2 ∣ n
  · exact even_mirror (h.trim (by decide)) he hr
  have hn := h.left
  obtain ⟨hd,hp⟩ := from_mirror (h.trim (by decide)) hr
  have h₁ : Zone (5*(n-1)) 2700 := move h (by omega) (by omega)
  exact even_mirror (third h₁ hd (by decide)) (by omega) hp

/-- A left exception 5n−2 can occur only at an odd index n. -/
theorem event_odd (h : Zone (5*n) 12000) (hl : value 1 4 (5*n-2) = 0) : ¬ 2 ∣ n := by
  intro he
  have hn := h.left
  obtain ⟨hc,ht⟩ := from_event (h.trim (by decide)) hl
  have h₁ : Zone (5*(n/2)) 6000 := half h he (by decide)
  have h₂ : Zone (5*(n/2-1)) 5600 := move h₁ (by omega) (by omega)
  have hz : value 1 4 (5*(n/2)-2) = 0 := by
    have ha : value 1 4 (5*(n/2)-1) ≠ 0 :=
      fun e => doubled_ne (by omega) (by omega) e hl
    apply Classical.byContradiction
    intro hz
    have gate := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (by omega) ha
      (by rw [show 5*(n/2)-1-4 = 5*(n/2-1) by omega]; exact nz h₂ (by decide))
      (by rw [show 5*(n/2)-1-1 = 5*(n/2)-2 by omega]; exact hz)
    rcases gate_cases gate with ⟨hd,hq⟩|⟨hd,_⟩
    · apply no_mirror (half h₂ (by omega) (by decide))
      rwa [show 5*((n/2-1)/2)+2 = (5*(n/2)-1)/2 by omega]
    · omega
  apply no_mirror (move h (m := n-1) (by omega) (by omega))
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · intro z
    have hd := (from_event (move h (m := n-1) (by omega) (by omega))
      (by rwa [show 5*(n-1)-2 = 5*(n-1)+2-4 by omega])).1
    omega
  · exact doubled_ne (by omega) (by omega) hz
  · intro gate
    rcases gate_cases gate with ⟨hd,_⟩|⟨_,hq⟩
    · omega
    · apply add_u_ne (by decide : 0 < 1) ht
      rwa [show 5*(n/3)-2+1 = (5*(n-1)+2)/3 by omega]

/-- The third-scale source forces the event at the original scale. -/
theorem to_event (h : Zone (5*n) 36000) (hd : 3 ∣ n)
    (he : value 1 4 (5*(n/3)-2) = 0) : value 1 4 (5*n-2) = 0 := by
  have hn := h.left
  have ho := event_odd (third h hd (by decide)) he
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · exact tripled_ne (by omega) (by omega) he
  · rw [show 5*n-2-1 = 5*(n-1)+2 by omega]
    exact no_mirror (move h (by omega) (by omega))
  · intro gate
    rcases gate_cases gate with ⟨ha,_⟩ | ⟨ha,_⟩ <;> omega

private theorem left_zero (h : Zone (5*n) 36001)
    (ha : value 1 4 (5*n-2) ≠ 0) (hb : value 1 4 (5*(n+1)-2) ≠ 0) :
    value 1 4 (5*n-1) = 0 := by
  have hn := h.left
  have h₁ : Zone (5*(n-1)) 5600 := move h (by omega) (by omega)
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · rw [show 5*n-1-4 = 5*(n-1) by omega]
    exact nz h₁ (by decide)
  · rwa [show 5*n-1-1 = 5*n-2 by omega]
  · intro gate
    rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,hz⟩
    · apply no_mirror (half h₁ (by omega) (by decide))
      rwa [show 5*((n-1)/2)+2 = (5*n-1)/2 by omega]
    · apply hb
      apply to_event (move h (by omega) (by omega)) (by omega)
      rwa [show 5*((n+1)/3)-2 = (5*n-1)/3 by omega]

private theorem right_zero (h : Zone (5*n) 36001) (h₃ : ¬ 3 ∣ n+1) :
    value 1 4 (5*n+1) = 0 := by
  have hn := h.left
  have h₁ : Zone (5*(n-1)) 8400 := move h (by omega) (by omega)
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · rw [show 5*n+1-4 = 5*(n-1)+2 by omega]
    exact no_mirror (h₁.trim (by decide))
  · rw [Nat.add_sub_cancel]
    exact nz h (by decide)
  · intro gate
    rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,hz⟩
    · have h₂ : Zone (5*(n+1)) 48 := move h (by omega) (by omega)
      have ht := (from_event (half h₂ (by omega) (by decide))
        (by rwa [show 5*((n+1)/2)-2 = (5*n+1)/2 by omega])).1
      omega
    · apply no_mirror (third h₁ (by omega) (by decide))
      rwa [show 5*((n-1)/3)+2 = (5*n+1)/3 by omega]

/-- One high-weight interval at the half scale supplies every
background assumption in `first`. -/
theorem of_zone (h : Zone (5*(k/2)) 36003) : Window k := by
  have localZone (m : Nat) (ha : k/2 ≤ m+2) (hb : m ≤ k/2+1) :
      Zone (5*m) 36001 := move h (by omega) (by omega)
  exact ⟨fun m ha hb => no_mirror ((localZone m ha hb).trim (by decide)),
    fun m ha hb he => (from_event ((localZone m ha hb).trim (by decide)) he).1,
    fun m ha hb => left_zero (localZone m ha hb),
    fun m ha hb => right_zero (localZone m ha hb)⟩

end IMark.Long.FirstEvent14
