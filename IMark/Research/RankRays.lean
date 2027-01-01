import IMark.Research.RayHeight
import IMark.Research.Waves23
import IMark.Research.Later23

/-!
# Conditional classification of the zero sequence for {2,3}

Assume that all sufficiently large multiples of five are nonzero.
The exceptional zero just before an even centre then repeats on
multiplication of the centre by three. The exceptions just before odd
centres and just after arbitrary centres can be recovered from these
even-centre events. This is a conditional statement throughout.
-/

namespace IMark.Long.Rays

open Tracks Waves23 OffsetGrid

variable {n x a b k : Nat}

/-- No sufficiently large multiple of five is a true zero. -/
def NoFive : Prop :=
  ∃ N, ∀ m, N ≤ m → 5 ∣ m → value 2 3 m ≠ 0

/-- The exception immediately before centre `10*n`. -/
def event (n : Nat) := L (10*n)

private def High (N : Nat) : Prop :=
  ∀ x, N ≤ x → 5 ∣ x → Zone x 2000

private theorem high_at (N : Nat)
    (h : ∀ x, N ≤ x → 5 ∣ x → value 2 3 x ≠ 0) :
    High (3^2000*(N+5)+10001) := by
  intro x hx hd
  refine ⟨by omega, ?_⟩
  intro y hy _ hr
  exact weight_after h 2000 y (by omega) (by omega)

private theorem eventually_high (h : NoFive) : ∃ N, High N := by
  obtain ⟨N,hn⟩ := h
  exact ⟨_,high_at N hn⟩

private theorem High.nz (h : High b) (hx : b ≤ x) (hd : 5 ∣ x) :
    value 2 3 x ≠ 0 :=
  weight_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2000)
    ((h x hx hd).high x (by omega) (by omega) rfl))

private theorem High.free (h : High b) (hx : 3*b ≤ x) (hd : 5 ∣ x) :
    0 ∉ divValues 2 3 x := by
  intro g
  rcases gate_cases g with ⟨h₂, z⟩ | ⟨h₃, z⟩ <;> exact h.nz (by omega) (by omega) z

private theorem High.pair (h : High b) (hx : 3*b+3 ≤ x) (hd : 5 ∣ x) :
    value 2 3 (x-2) = 0 ∨ value 2 3 (x-3) = 0 := by
  by_cases e : value 2 3 (x-2) = 0
  · exact Or.inl e
  right
  apply Classical.byContradiction
  intro f
  exact h.free (by omega) hd (gate_of_ne (by decide) (by decide) (by omega)
    (h.nz (by omega) hd) f e)

private theorem High.not_both (h : High b) (hx : 3*b+3 ≤ x) (hd : 10 ∣ x)
    (hl : L (x/2)) : ¬ L x := by
  intro hz
  have h₂ : value 2 3 (x-2) ≠ 0 := by
    intro e
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ hl
    rwa [show 2*(x/2-1) = x-2 by omega]
  have h₃ := (h.pair hx (by omega)).resolve_left h₂
  exact sub_u_ne (by decide) (by omega) hz (by
    rw [show x-1-2 = x-3 by omega]; exact h₃)

/-- Reversal of the right-origin implication. -/
private theorem right_rule (h : High b) (hx : 3*b+20 ≤ x) (hd : 5 ∣ x) :
    R x ↔ 2 ∣ x ∧ L (x/2) := by
  constructor
  · exact originR ((h x (by omega) hd).trim (by decide))
  · rintro ⟨he, hl⟩
    have hnot := h.not_both (x := x) (by omega) (by omega) hl
    have hg : ¬3 ∣ x+1 := by
      have hz := (h (x/2) (by omega) (by omega)).trim (by decide : 60 ≤ 2000)
      rcases originL hz hl with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    have h₂ : value 2 3 (x-2) ≠ 0 := by
      intro e
      apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ hl
      rwa [show 2*(x/2-1) = x-2 by omega]
    apply (real_zero_iff (by decide) (by decide) (by omega : 3 ≤ x+1)).mpr
    refine ⟨by rw [show x+1-3 = x-2 by omega]; exact h₂,
      by rw [show x+1-2 = x-1 by omega]; exact hnot, ?_⟩
    intro g
    have := gate_dvd g
    omega

/-- The odd exception before an even centre is inherited exactly by thirds. -/
private theorem event_rule (h : High b) (hn : b+20 ≤ n) :
    event n ↔ 3 ∣ n ∧ event (n/3) := by
  constructor
  · intro he
    obtain ⟨hd,hl⟩ := even_source (h (10*n) (by omega) (by omega)) he (by omega)
    refine ⟨by omega, ?_⟩
    unfold event
    rwa [show 10*(n/3) = 10*n/3 by omega]
  · rintro ⟨hd,hl⟩
    have h₃ : value 2 3 (10*n-3) ≠ 0 := by
      intro e
      apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ hl
      rwa [show 3*(10*(n/3)-1) = 10*n-3 by omega]
    have h₄ : value 2 3 (10*n-4) ≠ 0 := by
      intro e
      have hr : R (10*n-5) := by
        unfold R
        rwa [show 10*n-5+1 = 10*n-4 by omega]
      have := ((right_rule h (x := 10*n-5) (by omega) (by omega)).mp hr).1
      omega
    apply (real_zero_iff (by decide) (by decide) (by omega : 3 ≤ 10*n-1)).mpr
    refine ⟨by rw [show 10*n-1-3 = 10*n-4 by omega]; exact h₄,
      by rw [show 10*n-1-2 = 10*n-3 by omega]; exact h₃, ?_⟩
    intro g
    have := gate_dvd g
    omega

private theorem eighth (h : 8 ∣ n) : 5*n/2/2 = 10*(n/8) := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  omega

private theorem odd_rule (h : High b) (hn : 4*b+40 ≤ n) :
    L (10*n+5) ↔ event n ∧ 8 ∣ n ∧ event (n/8) := by
  have orig : L (10*n+5) → event n := by
    intro he
    have hs := h (10*n+5) (by omega) (by omega)
    have no := odd_excluded (hs.trim (by decide)) he (by omega)
    rcases originL (hs.trim (by decide)) he with ⟨_, _⟩ | ⟨hl, _, _⟩
    · omega
    · exact hl
  by_cases he : event n
  · have h3 := ((event_rule h (by omega : b+20 ≤ n)).mp he).1
    have hl : ¬ L (5*n) := by
      intro hz
      exact h.not_both (x := 10*n) (by omega) (by omega)
        (by rwa [show 10*n/2 = 5*n by omega]) he
    have hg : L (10*n+5) ↔ value 2 3 (5*n+2) ≠ 0 := by
      have step := (real_step (by decide : 0 < 2) (by decide : 2 < 3)
        (show value 2 3 (10*n-1) = 0 from he)).2.2
      change value 2 3 (10*n+5-1) = 0 ↔ _
      rw [show 10*n+5-1 = 10*n-1+(2+3) by omega, step]
      constructor
      · intro _ hz
        have ht : L (10*n+5) := by
          change value 2 3 (10*n+5-1) = 0
          rw [show 10*n+5-1 = 10*n-1+(2+3) by omega, step]
          assumption
        apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ hz
        rw [show 2*(5*n+2) = 10*n+5-1 by omega]
        exact ht
      · intro hq g
        rcases gate_cases g with ⟨_,hz⟩ | ⟨_,_⟩
        · apply hq
          rwa [show 5*n+2 = (10*n-1+(2+3))/2 by omega]
        · omega
    rw [hg]
    constructor
    · intro h₂
      have g := gate_of_ne (by decide) (by decide) (by omega) h₂
        (by rw [show 5*n+2-3 = 5*n-1 by omega]; exact hl)
        (by rw [Nat.add_sub_cancel]; exact h.nz (by omega) (by omega))
      rcases gate_cases g with ⟨hd,hz⟩ | ⟨_,_⟩
      · have hr : R (5*n/2) := by
          unfold R
          rwa [show 5*n/2+1 = (5*n+2)/2 by omega]
        obtain ⟨he',h₄⟩ := (right_rule h (x := 5*n/2) (by omega) (by omega)).mp hr
        have h8 : 8 ∣ n := by
          by_cases h' : 2 ∣ 5*n/2/2
          · omega
          have hs := h (5*n/2/2) (by omega) (by omega)
          exact False.elim (odd_excluded (hs.trim (by decide)) h₄ h' (by omega))
        rw [eighth h8] at h₄
        exact ⟨he, h8, h₄⟩
      · omega
    · rintro ⟨_,hd,h₈⟩ hz
      have hr := (right_rule h (x := 5*n/2) (by omega) (by omega)).mpr
        ⟨by omega, by rw [eighth hd]; exact h₈⟩
      apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ hr
      rwa [show 2*(5*n/2+1) = 5*n+2 by omega]
  · exact iff_of_false (fun h => he (orig h)) (fun h => he h.1)

private theorem two_rule (h : High b) (hn : b+20 ≤ n) :
    value 2 3 (5*n+2) = 0 ↔ ¬ L (5*n) ∧ (2 ∣ n → ¬ R (5*(n/2))) ∧
      (n%3 = 2 → ¬ L (5*((n+1)/3))) := by
  have hh := real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3)
    (by omega : 3 ≤ 5*n+2)
  constructor
  · intro hz
    have h₃ := (hh.mp hz).1
    refine ⟨by rw [show 5*n+2-3 = 5*n-1 by omega] at h₃; exact h₃, ?_, ?_⟩
    · intro hd he
      apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ he
      rwa [show 2*(5*(n/2)+1) = 5*n+2 by omega]
    · intro hd he
      apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ he
      rwa [show 3*(5*((n+1)/3)-1) = 5*n+2 by omega]
  · rintro ⟨hl,h₂,h₃⟩
    apply hh.mpr
    refine ⟨by rw [show 5*n+2-3 = 5*n-1 by omega]; exact hl,
      by rw [Nat.add_sub_cancel]; exact h.nz (by omega) (by omega), ?_⟩
    intro gate
    rcases gate_cases gate with ⟨hd,hz⟩ | ⟨hd,hz⟩
    · apply h₂ (by omega)
      unfold R
      rwa [show 5*(n/2)+1 = (5*n+2)/2 by omega]
    · apply h₃ (by omega)
      change value 2 3 (5*((n+1)/3)-1) = 0
      rwa [show 5*((n+1)/3)-1 = (5*n+2)/3 by omega]

private theorem three_rule (h : High b) (hn : b+20 ≤ n) :
    value 2 3 (5*n+3) = 0 ↔ ¬ R (5*n) ∧ (¬ 2 ∣ n → ¬ L (5*((n+1)/2))) ∧
      (3 ∣ n → ¬ R (5*(n/3))) := by
  have hh := real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3)
    (by omega : 3 ≤ 5*n+3)
  constructor
  · intro hz
    refine ⟨(hh.mp hz).2.1, ?_, ?_⟩
    · intro hd he
      apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ he
      rwa [show 2*(5*((n+1)/2)-1) = 5*n+3 by omega]
    · intro hd he
      apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ he
      rwa [show 3*(5*(n/3)+1) = 5*n+3 by omega]
  · rintro ⟨hr,h₂,h₃⟩
    apply hh.mpr
    refine ⟨by rw [Nat.add_sub_cancel]; exact h.nz (by omega) (by omega), hr, ?_⟩
    intro gate
    rcases gate_cases gate with ⟨hd,hz⟩ | ⟨hd,hz⟩
    · apply h₂ (by omega)
      change value 2 3 (5*((n+1)/2)-1) = 0
      rwa [show 5*((n+1)/2)-1 = (5*n+3)/2 by omega]
    · apply h₃ (by omega)
      unfold R
      rwa [show 5*(n/3)+1 = (5*n+3)/3 by omega]

/-- A complete description of the tail. To recover the five positions
around any large centre, first compute the even left exceptions, then
the odd ones, then the right exceptions and finally the two usual zeros. -/
structure Law (b : Nat) : Prop where
  pos : 0 < b
  center : ∀ n, b ≤ n → value 2 3 (5*n) ≠ 0
  even : ∀ n, b ≤ n → (event n ↔ 3 ∣ n ∧ event (n/3))
  odd : ∀ n, b ≤ n → (L (10*n+5) ↔ event n ∧ 8 ∣ n ∧ event (n/8))
  right : ∀ n, b ≤ n → (R (5*n) ↔ 2 ∣ n ∧ L (5*(n/2)))
  two : ∀ n, b ≤ n → (value 2 3 (5*n+2) = 0 ↔ ¬ L (5*n) ∧
    (2 ∣ n → ¬ R (5*(n/2))) ∧ (n%3 = 2 → ¬ L (5*((n+1)/3))))
  three : ∀ n, b ≤ n → (value 2 3 (5*n+3) = 0 ↔ ¬ R (5*n) ∧
    (¬ 2 ∣ n → ¬ L (5*((n+1)/2))) ∧ (3 ∣ n → ¬ R (5*(n/3))))

private theorem law_of_high (hb : High b) : Law (4*b+40) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n hn => hb.nz (by omega) (by omega)
  · exact fun n hn => event_rule hb (by omega)
  · exact fun n hn => odd_rule hb hn
  · intro n hn
    have hr := right_rule hb (x := 5*n) (by omega) (by omega)
    by_cases he : 2 ∣ n
    · rwa [show 5*n/2 = 5*(n/2) by omega, show (2 ∣ 5*n) = (2 ∣ n) by apply propext; omega] at hr
    · exact iff_of_false (fun z => by have := (hr.mp z).1; omega) (fun z => he z.1)
  · exact fun n hn => two_rule hb (by omega)
  · exact fun n hn => three_rule hb (by omega)

/-- A uniform lower bound on centre weights suffices for the ray law.
The caller may choose any available height estimate. -/
theorem classify_of_height (N : Nat)
    (h : ∀ x, N ≤ x → 5 ∣ x → 2000 ≤ weight 2 3 x) :
    Law (4*(N+10001)+40) := by
  apply law_of_high
  intro x hx hd
  refine ⟨by omega, ?_⟩
  intro y hy _ hr
  exact h y (by omega) (by omega)

/-- Explicit starting index of the ray law given a cutoff for centre hits. -/
def tailStart (N : Nat) := 4*(3^2000*(N+5)+10001)+40

theorem tailStart_le (N : Nat) (hn : 1 ≤ N) : tailStart N ≤ 3^3000 * N := by
  unfold tailStart
  omega

set_option exponentiation.threshold 3000 in
/-- The classification with a computable starting index. -/
theorem classify_at (N : Nat) (h : ∀ x, N ≤ x → 5 ∣ x → value 2 3 x ≠ 0) :
    Law (tailStart N) :=
  law_of_high (high_at N h)

theorem classify (h : NoFive) : ∃ b, Law b := by
  obtain ⟨N,hn⟩ := h
  exact ⟨_,classify_at N hn⟩

/-- Centres come from finitely many seeds by repeated multiplication by three. -/
def Ray (b n : Nat) : Prop :=
  ∃ r k, b ≤ r ∧ r < 3*b ∧ event r ∧ n = r * 3^k

theorem Law.ray (h : Law b) (hn : b ≤ n) : event n ↔ Ray b n := by
  constructor
  · intro he
    induction n using Nat.strongRecOn with
    | ind m ih =>
      by_cases hsmall : m < 3*b
      · exact ⟨m, 0, hn, hsmall, he, by simp⟩
      obtain ⟨hd, hm⟩ := (h.even m hn).mp he
      have := h.pos
      obtain ⟨r,k,hr,hb,h₀,hk⟩ := ih (m/3) (by omega) (by omega) hm
      refine ⟨r, k+1, hr, hb, h₀, ?_⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← hk]
      omega
  · rintro ⟨r,k,hr,_,he,hk⟩
    subst n
    clear hn
    induction k with
    | zero => simpa using he
    | succ k ih =>
      have hl := Nat.le_mul_of_pos_right r (by exact Nat.pow_pos (by decide : 0 < 3) : 0 < 3^k)
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact (h.even _ (by omega)).mpr ⟨by omega, by rwa [Nat.mul_div_cancel _ (by decide : 0 < 3)]⟩

/-- There must be at least one ray, even though the exceptional centres
have density zero under this hypothesis. -/
theorem Law.nonempty (h : Law b) : ∃ r, b ≤ r ∧ r < 3*b ∧ event r := by
  obtain ⟨m,lo,_,hz,hr⟩ := Later23.interval (N := 10*b+65) (by omega)
  rcases hr with hd | hd
  · apply False.elim
    apply h.center (m/5) (by omega)
    rwa [show 5*(m/5) = m by omega]
  · have he : event ((m+1)/10) := by
      change value 2 3 (10*((m+1)/10)-1) = 0
      rwa [show 10*((m+1)/10)-1 = m by omega]
    obtain ⟨r,_,h₁,h₂,h₃,_⟩ := (h.ray (by omega)).mp he
    exact ⟨r, h₁, h₂, h₃⟩

private theorem Law.left_source (h : Law b) (hn : 2*b ≤ n) (hl : L (5*n)) :
    ∃ j, b ≤ j ∧ event j ∧ 2*j ≤ n ∧ n ≤ 2*j+1 := by
  refine ⟨n/2, by omega, ?_, by omega, by omega⟩
  by_cases hd : 2 ∣ n
  · unfold event
    rwa [show 10*(n/2) = 5*n by omega]
  have hs := h.odd (n/2) (by omega)
  rw [show 10*(n/2)+5 = 5*n by omega] at hs
  exact (hs.mp hl).1

private theorem Law.right_source (h : Law b) (hn : 4*b ≤ n) (hr : R (5*n)) :
    ∃ j, b ≤ j ∧ event j ∧ 4*j ≤ n ∧ n ≤ 4*j+2 := by
  obtain ⟨hd,hl⟩ := (h.right _ (by omega)).mp hr
  obtain ⟨j,hj,he,h₁,h₂⟩ := h.left_source (by omega) hl
  exact ⟨j, hj, he, by omega, by omega⟩

/-- The five usual positions in block number `n`. -/
def Ordinary (n : Nat) : Prop :=
  value 2 3 (5*n) ≠ 0 ∧ value 2 3 (5*n+1) ≠ 0 ∧
  value 2 3 (5*n+2) = 0 ∧ value 2 3 (5*n+3) = 0 ∧ value 2 3 (5*n+4) ≠ 0

/-- A bounded neighbourhood of the exceptional rays in block coordinates. -/
def Close (b n : Nat) : Prop :=
  ∃ j d, Ray b j ∧ d ∈ [2,4,6,8,12] ∧ d*j ≤ n+1 ∧ n ≤ d*j+6

/-- Every exceptional block above the transient lies within one step
before or six steps after one of five dilates of an event. -/
theorem Law.outside (h : Law b) (hn : 12*b ≤ n) (hc : ¬ Close b n) :
    Ordinary n := by
  have left : ¬ L (5*n) := by
    intro hl
    obtain ⟨j,hj,he,h₁,h₂⟩ := h.left_source (by omega) hl
    exact hc ⟨j,2,(h.ray hj).mp he,by simp,by omega,by omega⟩
  have right : ¬ R (5*n) := by
    intro hr
    obtain ⟨j,hj,he,h₁,h₂⟩ := h.right_source (by omega) hr
    exact hc ⟨j,4,(h.ray hj).mp he,by simp,by omega,by omega⟩
  refine ⟨h.center n (by omega), right, (h.two n (by omega)).mpr ⟨left,?_,?_⟩,
    (h.three n (by omega)).mpr ⟨right,?_,?_⟩, ?_⟩
  · intro hd hr
    obtain ⟨j,hj,he,h₁,h₂⟩ := h.right_source (by omega) hr
    exact hc ⟨j,8,(h.ray hj).mp he,by simp,by omega,by omega⟩
  · intro hd hl
    obtain ⟨j,hj,he,h₁,h₂⟩ := h.left_source (by omega) hl
    exact hc ⟨j,6,(h.ray hj).mp he,by simp,by omega,by omega⟩
  · intro hd hl
    obtain ⟨j,hj,he,h₁,h₂⟩ := h.left_source (by omega) hl
    exact hc ⟨j,4,(h.ray hj).mp he,by simp,by omega,by omega⟩
  · intro hd hr
    obtain ⟨j,hj,he,h₁,h₂⟩ := h.right_source (by omega) hr
    exact hc ⟨j,12,(h.ray hj).mp he,by simp,by omega,by omega⟩
  · intro h₄
    have hl : L (5*(n+1)) := by
      change value 2 3 (5*(n+1)-1) = 0
      rwa [show 5*(n+1)-1 = 5*n+4 by omega]
    obtain ⟨j,hj,he,h₁,h₂⟩ := h.left_source (by omega) hl
    exact hc ⟨j,2,(h.ray hj).mp he,by simp,by omega,by omega⟩

private instance (n : Nat) : Decidable (Ordinary n) := by
  unfold Ordinary
  infer_instance

/-- Number of exceptional five-heap blocks strictly below block `N`. -/
def count (N : Nat) :=
  ((List.range N).filter fun i => decide (¬ Ordinary i)).length

private def coverList (b k : Nat) :=
  List.range (12*b) ++
    (List.range (2*b)).flatMap fun i =>
      (List.range (k+1)).flatMap fun t =>
        [2,4,6,8,12].flatMap fun d =>
          (List.range 8).map fun j => d*((b+i)*3^t)+j-1

private theorem cover_length (b k : Nat) :
    (coverList b k).length = 12*b + 2*b*((k+1)*40) := by
  simp only [coverList, List.length_append, List.length_range, List.length_flatMap,
    List.length_map, List.map_const', List.sum_replicate_nat]
  rfl

/-- A logarithmic upper bound with an explicit constant determined by the
threshold in the tail law. The cover may contain duplicates. -/
theorem Law.upper (h : Law b) (k : Nat) :
    count (3^k) ≤ 12*b + 2*b*((k+1)*40) := by
  unfold count
  rw [← cover_length]
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro n hn
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hn
  apply List.mem_append.mpr
  by_cases hsmall : n < 12*b
  · exact Or.inl (List.mem_range.mpr hsmall)
  right
  have hc : Close b n := Classical.byContradiction fun no => hn.2 (h.outside (by omega) no)
  obtain ⟨j,d,⟨r,t,hr,hb,_,he⟩,hd,hl,hu⟩ := hc
  have hd' : 0 < d := by
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  have hr' := h.pos
  have hp : 3^t ≤ j := by rw [he]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hp' := Nat.le_mul_of_pos_left j hd'
  have ht : t ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  apply List.mem_flatMap.mpr
  refine ⟨r-b, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨t, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨d, hd, List.mem_map.mpr ?_⟩
  refine ⟨n+1-d*j, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le hr, ← he]
  omega

/-- The guaranteed ray supplies one distinct exceptional block at each
power of three, giving a matching logarithmic lower bound. -/
theorem Law.lower (h : Law b) (k : Nat) : k ≤ count (6*b*3^k) := by
  obtain ⟨r,hr,hb,he⟩ := h.nonempty
  have hp := h.pos
  let block := fun i : Nat => 2*(r*3^i)-1
  have ge (i : Nat) : b ≤ r*3^i := Nat.le_trans hr
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have nodup : ((List.range k).map block).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp (R := (· ≠ ·))
    · intro i j ne eq
      have hi := ge i
      have hj := ge j
      unfold block at eq
      have same : 3^i = 3^j := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (by omega)
      exact ne <| Nat.le_antisymm
        ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (by omega))
        ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (by omega))
    · exact List.nodup_range
  unfold count
  have len : ((List.range k).map block).length = k := by simp
  conv => lhs; rw [← len]
  apply List.Nodup.length_le_of_subset nodup
  intro n hn
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  apply List.mem_filter.mpr
  constructor
  · have hpow : 3^i ≤ 3^k := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mpr
      (Nat.le_of_lt (List.mem_range.mp hi))
    have h₁ := Nat.mul_le_mul_left r hpow
    have h₂ := Nat.mul_le_mul_right (3^k) (show 2*r ≤ 6*b by omega)
    rw [Nat.mul_assoc] at h₂
    apply List.mem_range.mpr
    have := ge i
    unfold block
    omega
  · apply decide_eq_true
    intro ho
    have evt := (h.ray (ge i)).mpr ⟨r,i,hr,hb,he,rfl⟩
    apply ho.2.2.2.2
    unfold block
    have := ge i
    rw [show 5*(2*(r*3^i)-1)+4 = 10*(r*3^i)-1 by omega]
    exact evt

/-- In this branch a single legal seed already disagrees with the true
sequence at every point of an infinite progression. -/
theorem permanent (h : NoFive) :
    ∃ a, Legal 2 3 a (guess 2 3 a 0) ∧ ∀ k,
      guess 2 3 a 0 (a+2+k*5) = 0 ∧ value 2 3 (a+2+k*5) ≠ 0 := by
  obtain ⟨b,hb⟩ := eventually_high h
  let a := 5*b+3
  have hf := guess_legal (u := 2) (v := 3) (a := a) (b := 0)
    (by decide) (by decide) (by unfold a; omega) (by decide)
  refine ⟨a, hf, ?_⟩
  intro k
  have hs : guess 2 3 a 0 (a+2) = 0 := by rw [guess, ite_eq_right (by omega)]
  refine ⟨?_, hb.nz (by unfold a; omega) (by unfold a; omega)⟩
  apply propagate (k := k) (by decide : 0 < 2) (by decide : 2 < 3) hf.1 (by omega) hs
  intro j hj hle
  exact hb.free (by unfold a; omega) (by unfold a; omega)

end IMark.Long.Rays
