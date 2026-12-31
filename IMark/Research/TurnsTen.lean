import IMark.Research.TurnsBands

/-!
# A ten-step propagation rule for subtractions 1 and 4

An even zero propagates by ten given two specified zero followers
on the half row and at most one on the sixth row. Nothing about the
third row is prescribed. A possible interruption five steps later is
bypassed by a different chain of forced values.
-/

namespace IMark.Long.Bands.Ten

open Tracks

variable {n m k A B r : Nat}

abbrev P (m : Nat) := value 1 4 m = 0

/-- The two tests involving sixths cannot both be active. -/
structure Inputs (n : Nat) : Prop where
  left : P ((n+2)/2)
  right : P ((n+6)/2)
  eight : 6 ∣ n+8 → P ((n+8)/6)
  ten : 6 ∣ n+10 → P ((n+10)/6)

theorem no_gate (he : 2 ∣ m) (hm : 0 < m)
    (hn : ¬ P (m/2)) (hs : 6 ∣ m → P (m/6)) : 0 ∉ divValues 1 4 m := by
  intro h
  rcases gate_cases h with ⟨_,e⟩ | ⟨hd,e⟩
  · exact hn e
  apply quotient_ne (.inl rfl) (by omega) _ (hs (by omega))
  rwa [show 2*(m/6) = m/3 by omega]

private theorem blocked (he : 2 ∣ m) (hm : 0 < m) (h : P (m/2)) : ¬ P m := by
  intro hh
  apply quotient_ne (.inl rfl) (by omega) _ h
  rwa [show 2*(m/2) = m by omega]

/-- If the direct five-step propagation fails, its gate has to be a
division by three. Two positions earlier neither division is legal. -/
private theorem bypass (he : 2 ∣ n) (hn : P n) (h : Inputs n)
    (h₅ : ¬ P (n+5)) : P (n+8) := by
  have hd : 3 ∣ n+5 := by
    by_cases e : 0 ∈ divValues 1 4 (n+5)
    · have := gate_dvd e
      omega
    exact False.elim (h₅ ((real_step (by decide) (by decide) hn).2.2.mpr e))
  have h₂ := blocked (by omega : 2 ∣ n+2) (by omega) h.left
  have h₃ : P (n+3) := by
    have hp : 0 < n := by omega
    apply (real_zero_iff (by decide) (by decide) (by omega : 4 ≤ n+3)).mpr
    refine ⟨?_,?_,?_⟩
    · rw [show n+3-4 = n-1 by omega]
      exact sub_u_ne (by decide) (by omega) hn
    · rwa [show n+3-1 = n+2 by omega]
    intro he'
    have := gate_dvd he'
    omega
  apply (real_zero_iff (by decide) (by decide) (by omega : 4 ≤ n+8)).mpr
  refine ⟨?_,?_,no_gate (by omega) (by omega) ?_ h.eight⟩
  · rw [show n+8-4 = n+4 by omega]
    exact add_v_ne (by decide) hn
  · rw [show n+8-1 = n+3+4 by omega]
    exact add_v_ne (by decide) h₃
  rw [show (n+8)/2 = (n+6)/2+1 by omega]
  exact add_u_ne (by decide) h.right

theorem step (he : 2 ∣ n) (hn : P n) (h : Inputs n) : P (n+10) := by
  have h₉ : ¬ P (n+9) := by
    by_cases hz : P (n+5)
    · exact add_v_ne (by decide) hz
    exact add_u_ne (by decide) (bypass he hn h hz)
  have h₆ := blocked (by omega : 2 ∣ n+6) (by omega) h.right
  apply (real_zero_iff (by decide) (by decide) (by omega : 4 ≤ n+10)).mpr
  refine ⟨?_,?_,no_gate (by omega) (by omega) ?_ h.ten⟩
  · rwa [show n+10-4 = n+6 by omega]
  · rwa [show n+10-1 = n+9 by omega]
  rw [show (n+10)/2 = (n+2)/2+4 by omega]
  exact add_v_ne (by decide) h.left

theorem propagate (he : 2 ∣ n) (hn : P n)
    (h : ∀ j, j < k → Inputs (n+10*j)) : P (n+10*k) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact step (by omega) (ih (fun j hj => h j (by omega))) (h k (by omega))

/-- Projected flank classes `r±d` at the chosen divisor, with the
phase r expressed on the original scale. -/
def Flanks (d A B r : Nat) :=
  ∀ m, A ≤ m → m ≤ B → flank d m r → d ∣ m → P (m/d)

theorem flanks_input (he : 2 ∣ n) (hr : n%5 = (r+1)%5)
    (h₂ : Flanks 2 A B r) (h₆ : Flanks 6 A B r)
    (hl : A ≤ n+2) (hb : n+10 ≤ B) : Inputs n := by
  refine ⟨h₂ _ (by omega) (by omega) ?_ (by omega),
    h₂ _ (by omega) (by omega) ?_ (by omega),
    fun hd => h₆ _ (by omega) (by omega) ?_ hd,
    fun hd => h₆ _ (by omega) (by omega) ?_ hd⟩
  all_goals unfold flank; omega

theorem flanks_propagate (he : 2 ∣ n) (hr : n%5 = (r+1)%5) (hn : P n)
    (h₂ : Flanks 2 A B r) (h₆ : Flanks 6 A B r)
    (hl : A ≤ n+2) (hb : n+10*k ≤ B) : P (n+10*k) := by
  apply propagate he hn
  intro j hj
  exact flanks_input (by omega) (by omega) h₂ h₆ (by omega) (by omega)

/-- The ten-step chain blocks two entire five-step progressions. -/
theorem forbidden (hn : 4 ≤ n) (h : ∀ j, j ≤ k → P (n+10*j))
    (hl : n ≤ m+1) (hr : m ≤ n+10*k+1)
    (hm : (m+1)%5 = n%5 ∨ m%5 = (n+1)%5) : ¬ P m := by
  let j := (m+4-n)/10
  have hj : j ≤ k := by unfold j; omega
  have hz := h j hj
  have eq : m = n+10*j-1 ∨ m = n+10*j+1 ∨
      m = n+10*j-4 ∨ m = n+10*j+4 := by unfold j; omega
  rcases eq with e|e|e|e <;> rw [e]
  · exact sub_u_ne (by decide) (by omega) hz
  · exact add_u_ne (by decide) hz
  · exact sub_v_ne (by decide) (by omega) hz
  · exact add_v_ne (by decide) hz

theorem projected_inputs (he : 2 ∣ n)
    (hr : (3*n)%5 = (r+3)%5)
    (h₆ : Flanks 6 A B r) (h₁₈ : Flanks 18 A B r)
    (hl : A ≤ 3*n) (hb : 3*n+30*k ≤ B) :
    ∀ i, i < k → Inputs (n+10*i) := by
  intro i hi
  let m := n+10*i
  have hlow : A ≤ 3*m := by unfold m; omega
  have hhigh : 3*m+30 ≤ B := by unfold m; omega
  have hm : (3*m)%5 = (r+3)%5 ∧ 2 ∣ m := by unfold m; omega
  change Inputs m
  constructor
  · have h := h₆ (3*(m+2)) (by omega) (by omega) (by unfold flank; omega) (by omega)
    rwa [show (m+2)/2 = 3*(m+2)/6 by omega]
  · have h := h₆ (3*(m+6)) (by omega) (by omega) (by unfold flank; omega) (by omega)
    rwa [show (m+6)/2 = 3*(m+6)/6 by omega]
  · intro hd
    have h := h₁₈ (3*(m+8)) (by omega) (by omega) (by unfold flank; omega) (by omega)
    rwa [show (m+8)/6 = 3*(m+8)/18 by omega]
  · intro hd
    have h := h₁₈ (3*(m+10)) (by omega) (by omega) (by unfold flank; omega) (by omega)
    rwa [show (m+10)/6 = 3*(m+10)/18 by omega]

/-- A window with one complete half progression, complete projected
flanks at divisors 6 and 18, and a
single correctly placed true zero in the third row, gives two entire
unblocked tracks at the original scale. -/
theorem clear (hn : 4 ≤ n) (he : 2 ∣ n) (hr : (3*n)%5 = (r+3)%5) (hp : P n)
    (h₂ : Full 1 4 2 A B (r+3)) (h₆ : Flanks 6 A B r) (h₁₈ : Flanks 18 A B r)
    (hl : A ≤ 3*n) (hb : 3*n+30*k ≤ B)
    (lo : 3*n+7 ≤ m) (hi : m ≤ 3*n+30*k+3)
    (hm : m%5 = r%5 ∨ m%5 = (r+1)%5) : 0 ∉ divValues 1 4 m := by
  intro gate
  rcases gate_cases gate with ⟨hd,hz⟩ | ⟨hd,hz⟩
  · rcases hm with h|h
    · have z := h₂ (m-2) (by omega) (by omega) (by omega) (by omega)
      exact add_u_ne (by decide) z (by rwa [show (m-2)/2+1 = m/2 by omega])
    have z := h₂ (m-8) (by omega) (by omega) (by omega) (by omega)
    exact add_v_ne (by decide) z (by rwa [show (m-8)/2+4 = m/2 by omega])
  have hw := projected_inputs he hr h₆ h₁₈ hl hb
  exact forbidden hn (k := k) (fun j hj => propagate he hp fun i hi => hw i (by omega))
    (m := m/3) (by omega) (by omega) (by omega) hz

/-- No assumptions on the unknown ninth and twenty-seventh rows or
on the top trajectory enter the bound. -/
theorem bound {c : Nat} (hn : 4 ≤ n) (he : 2 ∣ n)
    (hr : (3*n)%5 = (r+3)%5) (hp : P n)
    (h₂ : Full 1 4 2 A B (r+3)) (h₆ : Flanks 6 A B r) (h₁₈ : Flanks 18 A B r)
    (hl : A ≤ 3*n) (hb : 3*n+30*k ≤ B) (hc : PaperBound 1 4 c) : 30*k+4 ≤ c := by
  have h := twin_bound (by decide) (by decide) hc (n := 3*n+2) (k := 6*k) (s := 1)
    (by omega) (.inl rfl) (by
      intro j hj hk
      exact clear hn he hr hp h₂ h₆ h₁₈ hl hb (by omega) (by omega) (by omega)) (by
      intro j hj hk
      exact clear hn he hr hp h₂ h₆ h₁₈ hl hb (by omega) (by omega) (by omega))
  omega

end IMark.Long.Bands.Ten
