import IMark.Research.Tracks
import IMark.Research.RankCuts

/-!
# Propagation from two complete quotient progressions

All coordinates below are measured on the top row. A complete
progression at divisor d requires a zero at m/d only when d divides m.
Two complete progressions at the same residue force two unblocked
progressions. Exactly one of those two carries true zeros throughout
the interior. With just one common unblocked progression its true
zeros form a suffix.
-/

namespace IMark.Long.Bands

open Tracks

variable {u v d A B r x y s t c r₂ r₃ : Nat}

def Full (u v d A B r : Nat) :=
  ∀ m, A ≤ m → m ≤ B → m%5 = r%5 → d ∣ m → value u v (m/d) = 0

def Free (u v A B r : Nat) :=
  ∀ m, A ≤ m → m ≤ B → m%5 = r%5 → 0 ∉ divValues u v m

private theorem exclude (g : Rank.Star u v) (hd : d = 2 ∨ d = 3)
    (h : Full u v d A B r) (hl : A+12 ≤ x) (hr : x ≤ B)
    (hf : flank (2*u) x r) (hx : d ∣ x) : value u v (x/d) ≠ 0 := by
  have hg := g.pos
  have base (j : Nat) (hj : j = u ∨ j = v) (hm : (x-d*j)%5 = r%5) :
      value u v (x/d) ≠ 0 := by
    have lo : A ≤ x-d*j := by
      rcases hd with rfl|rfl <;> rcases hj with rfl|rfl <;> unfold Rank.Star at g <;> omega
    have dd : d ∣ x-d*j := Nat.dvd_sub hx (Nat.dvd_mul_right _ _)
    have hh := h (x-d*j) lo (by omega) hm dd
    have he : (x-d*j)/d+j = x/d := by
      rcases hd with rfl|rfl <;> rcases hj with rfl|rfl <;> unfold Rank.Star at g <;> omega
    rw [← he]
    rcases hj with rfl|rfl
    · exact add_u_ne hg.1 hh
    exact add_v_ne (by omega) hh
  unfold Rank.Star at g
  rcases hd with rfl|rfl <;> rcases hf with h₀|h₀
  · exact base v (.inr rfl) (by omega)
  · exact base u (.inl rfl) (by omega)
  · exact base u (.inl rfl) (by omega)
  · exact base v (.inr rfl) (by omega)

theorem common (g : Rank.Star u v) (h₂ : Full u v 2 A B r₂)
    (h₃ : Full u v 3 A B r₃) (f₂ : flank (2*u) s r₂) (f₃ : flank (2*u) s r₃) :
    Free u v (A+12) B s := by
  intro m hl hr he gate
  rcases gate_cases gate with ⟨hd,hz⟩|⟨hd,hz⟩
  · exact exclude g (.inl rfl) h₂ hl hr (by unfold flank at *; omega) hd hz
  exact exclude g (.inr rfl) h₃ hl hr (by unfold flank at *; omega) hd hz

theorem Free.persist (h : Free u v A B r) (g : Rank.Star u v)
    (hl : A ≤ x) (hr : y ≤ B) (hxy : x ≤ y) (hx : x%5 = r%5) (hy : y%5 = r%5)
    (hz : value u v x = 0) : value u v y = 0 := by
  have hg := g.pos
  have sum : u+v = 5 := by unfold Rank.Star at g; omega
  have he : y = x+((y-x)/5)*(u+v) := by rw [sum]; omega
  rw [he]
  suffices ht : ∀ j, j ≤ (y-x)/5 → value u v (x+j*(u+v)) = 0 from ht _ (Nat.le_refl _)
  intro j
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    intro hj
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply (real_step hg.1 hg.2 (ih (by omega))).2.2.mpr
    rw [sum]
    exact h _ (by omega) (by omega) (by omega)

/-- If synchronization takes at most c positions, every sufficiently
late point in a common free progression must have value zero. -/
theorem Free.after (h : Free u v A B r) (g : Rank.Star u v) (hc : PaperBound u v c)
    (hl : A+c+6 ≤ x) (hr : x ≤ B) (hx : x%5 = r%5) : value u v x = 0 := by
  have hg := g.pos
  have sum : u+v = 5 := by unfold Rank.Star at g; omega
  let a := A+4+(r+5-(A+4)%5)%5
  have ha : A+4 ≤ a ∧ a ≤ A+8 := by unfold a; omega
  have hm : a%5 = r%5 := by unfold a; omega
  by_cases ge : a ≤ x
  · apply Classical.byContradiction
    intro ne
    have e := track_bound hg.1 hg.2 hc (n := a) (k := (x-a)/5)
      (by omega) (by
        intro j _ hj
        rw [sum]
        exact h _ (by omega) (by omega) (by omega))
      (by rwa [show a+(x-a)/5*(u+v) = x by rw [sum]; omega])
    rw [sum] at e
    unfold Rank.Star at g
    omega
  omega

/-- The input phases may differ. A uniform bound forces the common
unblocked phase to become complete after the indicated margin. -/
theorem forced (g : Rank.Star u v) (h₂ : Full u v 2 A B r₂)
    (h₃ : Full u v 3 A B r₃) (f₂ : flank (2*u) s r₂) (f₃ : flank (2*u) s r₃)
    (hc : PaperBound u v c) : Full u v 1 (A+c+18) B s := by
  intro x hl hr hx _
  rw [Nat.div_one]
  exact (common g h₂ h₃ f₂ f₃).after g hc (by omega) hr hx

private theorem middle (g : Rank.Star u v) (h₂ : Full u v 2 A B r)
    (h₃ : Full u v 3 A B r) (hl : A+12 ≤ x) (hr : x ≤ B)
    (hf : flank (2*u) x r) : 0 ∉ divValues u v x :=
  common g h₂ h₃ hf hf x hl hr rfl

private theorem nearby (g : Rank.Star u v) (h₂ : Full u v 2 A B r)
    (h₃ : Full u v 3 A B r) (hl : A+60 ≤ B) :
    ∃ x, A+12 ≤ x ∧ x ≤ A+60 ∧ flank (2*u) x r ∧ value u v x = 0 := by
  apply Classical.byContradiction
  intro ne
  have hg := g.pos
  have gg := g
  unfold Rank.Star at gg
  have absent (m : Nat) (lo : A+12 ≤ m) (hi : m ≤ A+60)
      (hm : flank (2*u) m r) : value u v m ≠ 0 :=
    fun h => ne ⟨m,lo,hi,hm,h⟩
  have pat : Pattern u v (A+16) (A+56) r := by
    intro m lo hi hm
    apply Classical.byContradiction
    intro h
    rcases hm with e|e
    · have a : flank (2*u) (m+v) r := by unfold flank; omega
      have b : flank (2*u) (m+v-u) r := by unfold flank; omega
      apply middle g h₂ h₃ (by omega) (by omega) a
      exact gate_of_ne hg.1 hg.2 (by omega) (absent _ (by omega) (by omega) a)
        (by simpa using h) (absent _ (by omega) (by omega) b)
    · have a : flank (2*u) (m+u) r := by unfold flank; omega
      have b : flank (2*u) (m+u-v) r := by unfold flank; omega
      apply middle g h₂ h₃ (by omega) (by omega) a
      exact gate_of_ne hg.1 hg.2 (by omega) (absent _ (by omega) (by omega) a)
        (absent _ (by omega) (by omega) b) (by simpa using h)
  let q := (A+21)/2+(3*r+5-((A+21)/2)%5)%5
  have hlo : A+20 ≤ 2*q := by unfold q; omega
  have hhi : 2*q ≤ A+29 := by unfold q; omega
  have hm : (2*q)%5 = r%5 := by unfold q; omega
  have hz := h₂ (2*q) (by omega) (by omega) hm (Nat.dvd_mul_right 2 q)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hz
  have hn : Neighbour u v 12 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact neighbour14
    intro m low bad
    exact neighbour23 m low (fun z h₁ h₂ => bad z h₁ (by omega))
  refine hn q (by omega) ?_ hz
  intro y h₁ h₂' he
  exact quotient_ne (.inl rfl) (by omega)
    (pat (2*y) (by omega) (by omega) (by unfold flank at *; omega))

/-- Two equal projected phases select exactly one of the two output
phases, with constant loss on the left and no loss on the right. -/
theorem transfer (g : Rank.Star u v) (h₂ : Full u v 2 A B r)
    (h₃ : Full u v 3 A B r) (hl : A+60 ≤ B) :
    ∃ x, A+12 ≤ x ∧ x ≤ A+60 ∧ flank (2*u) x r ∧ value u v x = 0 ∧
      ∀ y, A+64 ≤ y → y ≤ B → flank (2*u) y r →
        (value u v y = 0 ↔ y%5 = x%5) := by
  obtain ⟨x,ha,hb,hf,hz⟩ := nearby g h₂ h₃ hl
  have free := common g h₂ h₃ hf hf
  refine ⟨x,ha,hb,hf,hz,?_⟩
  intro y lo hi hy
  have hg := g.pos
  have hit (z : Nat) (hz' : x ≤ z) (hle : z ≤ B) (he : z%5 = x%5) :
      value u v z = 0 := free.persist g ha hle hz' rfl he hz
  refine ⟨?_,hit y (by omega) hi⟩
  intro e
  by_cases he : y%5 = x%5
  · exact he
  unfold Rank.Star at g
  have h : (y-u)%5 = x%5 ∨ (y-v)%5 = x%5 := by unfold flank at *; omega
  rcases h with h|h
  · exact False.elim (sub_u_ne hg.1 (by omega) e (hit _ (by omega) (by omega) h))
  exact False.elim (sub_v_ne (by omega) (by omega) e (hit _ (by omega) (by omega) h))

theorem bound (g : Rank.Star u v) (h₂ : Full u v 2 A B r)
    (h₃ : Full u v 3 A B r) (hc : PaperBound u v c) : B ≤ A+c+14 := by
  have hg := g.pos
  unfold Rank.Star at g
  have sum : u+v = 5 := by omega
  let n := A+7+(r+2*u+5-(A+7)%5)%5
  have hn : A+7 ≤ n ∧ n ≤ A+11 := by unfold n; omega
  have he : n%5 = (r+2*u)%5 := by unfold n; omega
  by_cases hb : n+u ≤ B
  · have h := twin_bound hg.1 hg.2 hc (n := n) (s := u) (k := (B-n-u)/5)
      (by omega) (.inl rfl) (by
        intro j hj hle
        rw [sum]
        exact middle g h₂ h₃ (by omega) (by omega) (by unfold flank; omega)) (by
        intro j hj hle
        rw [sum]
        exact middle g h₂ h₃ (by omega) (by omega) (by unfold flank; omega))
    rw [sum] at h
    omega
  omega

end IMark.Long.Bands
