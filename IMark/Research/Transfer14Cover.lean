import IMark.Research.Transfer14CoverModel
import IMark.Research.Density

/-!
# A finite test for the uniform bound in the first starred game

On each of twenty rows we observe just the zeros at multiples of five.
If the observation is constant on each row, some actual guess survives
at least 5k+4 steps. The constants in different rows may be different.

If all twenty observations are merely nonincreasing, slide the test
twenty times. Each failed test causes a strict decrease in a sum of
twenty bits. There cannot be twenty-one strict decreases.
-/

namespace IMark.Long.Rank.Phase14.Cover

open IMark.Long.Tracks Density

variable {n r k c a b x y : Nat}

private theorem central (n r : Nat) : 5 ∣ origin n r := by
  unfold origin
  omega

private theorem adjacent (h : Constant n r k) (hz : Zero (origin n r))
    (hl : origin n r ≤ x+1) (hu : x ≤ origin n r+5*k+1) (hm : x%5 = 1 ∨ x%5 = 4) :
    ¬ Zero x := by
  have := central n r
  intro hx
  rcases hm with h₁|h₄
  · exact sub_u_ne (by decide) (by omega) hx
      ((h (x-1) (by omega) (by omega) (by omega)).mpr hz)
  · exact add_u_ne (by decide) hx
      ((h (x+1) (by omega) (by omega) (by omega)).mpr hz)

/-- A long constant progression in each row forces at least this much
delay, whether the row constants are zero-valued or not. -/
theorem lower (hn : 2 ≤ n) (hk : 80 ≤ k) (h : ∀ r, r < 20 → Constant n r k)
    (hc : PaperBound 1 4 c) : 5*k+4 ≤ c := by
  obtain ⟨r,hr,hi,alt⟩ := triangle hn hk h
  have ha := origin_large hn r
  have hd := central n r
  have h₂ := origin_half n hr hi.1
  have h₃ := origin_third n hr hi.2
  have l := h (r-4) (by omega)
  have t := h (r-1) (by omega)
  rw [Nat.mul_comm 5]
  rcases alt with ⟨hz,hp,hq⟩|⟨hp,hq⟩
  · apply track_bound (n := origin n r) (by decide) (by decide) hc (by omega)
    · intro j hj hu hg
      rcases gate_cases hg with ⟨he,hx⟩|⟨he,hx⟩
      · apply hp
        exact (l _ (by omega) (by omega) (by omega)).mp hx
      · apply hq
        exact (t _ (by omega) (by omega) (by omega)).mp hx
    · exact fun he => hz ((h r hr _ (by omega) (by omega) (by omega)).mp he)
  · have free (s : Nat) (hs : s = 2 ∨ s = 3) (j : Nat) (hj : j ≤ k) :
        0 ∉ divValues 1 4 (origin n r+s+j*5) := by
      intro hg
      rcases gate_cases hg with ⟨he,hx⟩|⟨he,hx⟩
      · exact adjacent l hp (by omega) (by omega) (by omega) hx
      · exact adjacent t hq (by omega) (by omega) (by omega) hx
    exact twin_bound (n := origin n r+2) (s := 1) (by decide) (by decide) hc
      (by omega) (Or.inl rfl) (fun j _ hj => free 2 (Or.inl rfl) j hj)
      (fun j _ hj => free 3 (Or.inr rfl) j hj)

def width (c : Nat) := max 80 ((c+1)/5)
def stride (c : Nat) := (width c+11)/6

theorem change (hn : 2 ≤ n) (hc : PaperBound 1 4 c) :
    ∃ r, r < 20 ∧ ¬ Constant n r (width c) := by
  apply Classical.byContradiction
  intro no
  have h := lower hn (k := width c) (by unfold width; omega)
    (fun r hr => Classical.byContradiction fun he => no ⟨r,hr,he⟩) hc
  unfold width at h
  omega

private def Descending (a b : Nat) : Prop :=
  ∀ y, a < y → y ≤ b → 5 ∣ y → Zero y → Zero (y-5)

private theorem Descending.down (h : Descending a b) (ha : a ≤ x) (hb : y ≤ b)
    (hle : x ≤ y) (hd : 5 ∣ x) (he : 5 ∣ y) (hz : Zero y) : Zero x := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : y = x
    · exact e ▸ hz
    exact ih (y-5) (by omega) (by omega) (by omega) (by omega) (h y (by omega) hb he hz)

private theorem Descending.mono (h : Descending a b) (ha : a ≤ x) (hb : y ≤ b)
    (hle : x ≤ y) (hd : 5 ∣ x) (he : 5 ∣ y) : mark 1 4 y ≤ mark 1 4 x := by
  have hp := h.down ha hb hle hd he
  unfold Zero at hp
  unfold mark
  split <;> split <;> grind

private theorem sum_lt {f g : Nat → Nat} (h : ∀ i, i < k → f i ≤ g i)
    (e : ∃ i, i < k ∧ f i < g i) : total f 0 k < total g 0 k := by
  suffices aux : ∀ n, n ≤ k →
      total f 0 n ≤ total g 0 n ∧ ((∃ i, i < n ∧ f i < g i) → total f 0 n < total g 0 n) from
    (aux k (by omega)).2 e
  intro n
  induction n with
  | zero => simp [total]
  | succ n ih =>
    intro hn
    obtain ⟨le,lt⟩ := ih (by omega)
    rw [total_add, total_add g, Nat.zero_add]
    simp only [total,Nat.add_zero]
    have := h n (by omega)
    refine ⟨by omega,?_⟩
    rintro ⟨i,hi,he⟩
    by_cases e : i = n
    · subst i; omega
    have := lt ⟨i,by omega,he⟩
    omega

private def start (n r : Nat) := origin n r-30
private def score (n : Nat) := total (fun r => mark 1 4 (start n r)) 0 20

private theorem score_le (n : Nat) : score n ≤ 20 := by
  suffices aux : ∀ i k, total (fun r => mark 1 4 (start n r)) i k ≤ k from aux 0 20
  intro i k
  induction k generalizing i with
  | zero => simp [total]
  | succ k ih =>
    rw [total]
    have := ih (i+1)
    unfold mark at *
    split <;> omega

private theorem start_mono (r : Nat) (h : a ≤ b) : start a r ≤ start b r := by
  have := Nat.mul_le_mul_left (scale r) h
  unfold start origin
  omega

private theorem advance (n r c : Nat) : origin n r + 5*width c ≤ start (n+stride c) r := by
  have := Nat.le_mul_of_pos_left (stride c) (scale_pos r)
  unfold start origin
  rw [Nat.mul_add (scale r)]
  unfold stride at *
  omega

private theorem decrease (hn : 2 ≤ n) (hc : PaperBound 1 4 c)
    (h : ∀ r, r < 20 → Descending (start n r) (start (n+stride c) r)) :
    score (n+stride c) < score n := by
  have ends (m r : Nat) : 5 ∣ start m r := by
    have := central m r
    unfold start
    omega
  unfold score
  apply sum_lt
  · intro r hr
    exact (h r hr).mono (Nat.le_refl _) (Nat.le_refl _)
      (start_mono r (by omega)) (ends _ _) (ends _ _)
  obtain ⟨r,hr,hnc⟩ := change hn hc
  refine ⟨r,hr,?_⟩
  apply Nat.lt_of_not_ge
  intro le
  have same (x : Nat) (hl : origin n r ≤ x + 30) (hu : x ≤ origin n r+5*width c)
      (hd : 5 ∣ x) : mark 1 4 x = mark 1 4 (start n r) := by
    have h₁ : start n r ≤ x := by unfold start; omega
    have h₂ : x ≤ start (n+stride c) r := Nat.le_trans hu (advance n r c)
    have := (h r hr).mono (Nat.le_refl _) h₂ h₁ (ends _ _) hd
    have := (h r hr).mono h₁ (Nat.le_refl _) h₂ hd (ends _ _)
    omega
  apply hnc
  intro x hl hu hd
  unfold Zero
  rw [← mark_iff,← mark_iff,same _ hl hu hd,same _ (by omega) (by omega) (central n r)]

/-- A uniform delay bound forces a new central zero in at least one
of twenty additive intervals. -/
theorem rise (hn : 2 ≤ n) (hc : PaperBound 1 4 c) :
    ∃ d m, d ∣ 432 ∧ 6*(d*n) ≤ m+6 ∧ m ≤ 6*(d*(n+21*stride c)) ∧
      Zero (5*m) ∧ ¬ Zero (5*m-5) := by
  apply Classical.byContradiction
  intro none
  have down (k : Nat) (hk : k ≤ 20) (r : Nat) (hr : r < 20) :
      Descending (start (n+k*stride c) r) (start (n+k*stride c+stride c) r) := by
    intro y hl hu hd hy
    have h₁ := start_mono r (show n ≤ n+k*stride c by omega)
    have h₂ := start_mono r (show n+k*stride c+stride c ≤ n+21*stride c by
      have := Nat.mul_le_mul_right (stride c) hk
      omega)
    apply Classical.byContradiction
    intro hp
    apply none
    refine ⟨scale r,y/5,scale_dvd hr,?_,?_,?_,?_⟩
    · unfold start origin at h₁ hl
      omega
    · unfold start origin at h₂ hu
      omega
    · rwa [Nat.mul_div_cancel' hd]
    · rwa [Nat.mul_div_cancel' hd]
  have loss (i : Nat) (hi : i ≤ 21) : score (n+i*stride c)+i ≤ score n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc n (i*stride c) (stride c)]
      have := decrease (n := n+i*stride c) (by omega) hc (down i (by omega))
      have := ih (by omega)
      omega
  have := loss 21 (by decide)
  have := score_le n
  omega

end IMark.Long.Rank.Phase14.Cover
