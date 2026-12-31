import IMark.Research.AmplificationData

/-!
# Disagreement from three levels of empty quotient tracks

Only the quotient positions in `Empty` are prescribed. The actual
top row can contain a zero at every centre or at none of them in
the interior. In either case two legal seeds are kept apart on the
whole interior progression.
-/

namespace IMark.Long.Amplification

open Tracks

variable {g : Config} {A B r n m j k x z a c : Nat}

/-- Test division by the indicated products at points on one progression.
There is no hypothesis on the actual value at the top. -/
def Empty (g : Config) (A B r : Nat) : Prop :=
  ∀ d ∈ g.divisors, ∀ m, A ≤ m → m ≤ B → m%5 = r%5 → d ∣ m →
    value g.u g.v (m/d) ≠ 0

structure Ready (g : Config) : Prop where
  valid : WellFormed g
  sum : g.u+g.v = 5
  half : 2 ∈ g.divisors
  third : 3 ∈ g.divisors
  safe : Safe g

theorem ready14 : Ready cfg14 :=
  ⟨by unfold WellFormed Config.span cfg14; decide, rfl, by decide, by decide, safe14⟩

theorem ready23 : Ready cfg23 :=
  ⟨by unfold WellFormed Config.span cfg23; decide, rfl, by decide, by decide, safe23⟩

theorem Empty.free (h : Empty g A B r) (hg : Ready g)
    (hl : A ≤ m) (hr : m ≤ B) (hm : m%5 = r%5) : 0 ∉ divValues g.u g.v m := by
  intro gate
  rcases gate_cases gate with ⟨hd, hz⟩ | ⟨hd, hz⟩
  · exact h _ hg.half m hl hr hm hd hz
  · exact h _ hg.third m hl hr hm hd hz

/-- A candidate full-value trace. Up to `z`, replace a zero update on
the chosen residue by one. The certificate proves that the replacement
is never used after the chosen initial block. -/
def avoid (g : Config) (r z n : Nat) : Nat :=
  if 0 < g.u ∧ g.u < g.v ∧ g.v ≤ n then
    let q := mex (avoid g r z (n-g.v) :: avoid g r z (n-g.u) :: divValues g.u g.v n)
    if n ≤ z ∧ n%5 = r%5 ∧ q = 0 then 1 else q
  else 1
termination_by n

theorem avoid_nonzero (hm : m ≤ z) (hr : m%5 = r%5) : avoid g r z m ≠ 0 := by
  rw [avoid]
  split
  · simp only [hm, hr, true_and]
    split <;> omega
  · decide

private theorem avoid_other (hg : Ready g) (hm : g.v ≤ m) (hr : m%5 ≠ r%5) :
    avoid g r z m = 0 ↔
      avoid g r z (m-g.v) ≠ 0 ∧ avoid g r z (m-g.u) ≠ 0 ∧ 0 ∉ divValues g.u g.v m := by
  rw [avoid, ite_eq_left ⟨hg.valid.1, hg.valid.2.1, hm⟩]
  dsimp only
  rw [ite_eq_right (by omega), mex_eq_zero_iff]
  simp [eq_comm]

private theorem mex_length (xs : List Nat) : mex xs ≤ xs.length := by
  have hs : List.range (mex xs) ⊆ xs := fun _ hi => mem_of_lt_mex (List.mem_range.mp hi)
  simpa using List.nodup_range.length_le_of_subset hs

private theorem avoid_small (hg : Ready g) (hm : g.v ≤ m) :
    avoid g r z m ≤ (moves g.u g.v m).length := by
  have hu := hg.valid.1
  have hv := hg.valid.2.1
  rw [avoid, ite_eq_left ⟨hu, hv, hm⟩]
  dsimp only
  have hw := mex_length (avoid g r z (m-g.v) :: avoid g r z (m-g.u) :: divValues g.u g.v m)
  simp only [moves, IMark.moves, show 0 < g.v ∧ g.v ≤ m by omega,
    show 0 < g.u ∧ g.u ≤ m by omega, true_and, ite_true, divValues,
    List.length_cons, List.length_map] at hw ⊢
  have bound (P : Prop) [Decidable P] (q n : Nat) (hq : q ≤ n) (hn : 1 ≤ n) :
      (if P then 1 else q) ≤ n := by split <;> assumption
  exact bound _ _ _ hw (by omega)

private theorem model_empty (h : Empty g A B r) (hg : Ready g)
    (ha : A + g.past ≤ x) (hb : x + g.future ≤ B) (hr : x%5 = r%5) :
    ∀ d, d ∈ g.divisors → ∀ t, t ≤ g.span → 5 ∣ t →
      ¬Predecessor.QuotientZero g.game (x+g.future) d t := by
  have hf := hg.valid.2.2.2.1
  rintro d hd t ht ht₅ ⟨_, hm, hz⟩
  unfold Config.span at ht
  exact h d hd _ (by omega) (by omega) (by omega) hm hz

theorem Empty.blocked (h : Empty g A B r) (hg : Ready g)
    (ha : A + g.past ≤ x) (hb : x + g.future ≤ B) (hr : x%5 = r%5)
    (hs : g.start ≤ x + g.future) (hx : x ≤ z) :
    avoid g r z (x-g.u) = 0 ∨ avoid g r z (x-g.v) = 0 := by
  let w : Window := ⟨g, x+g.future, fun i => avoid g r z i = 0⟩
  have hm : Model w := by
    refine ⟨hg.valid, hs, model_empty h hg ha hb hr, ?_, ?_⟩
    · intro t ht ht₅
      change g.future ≤ t ∧ t ≤ g.span at ht
      have hf := hg.valid.2.2.2.1
      apply avoid_nonzero (by change x+g.future-t ≤ z; omega)
      change (x+g.future-t)%5 = r%5
      unfold Config.span at ht
      omega
    · intro t ht ht₅
      change g.future ≤ t ∧ t ≤ g.span at ht
      have hf := hg.valid.2.2.2.1
      have hp := hg.valid.2.2.1
      have he := avoid_other (g := g) (r := r) (m := x+g.future-t) (z := z)
        hg (by omega) (by omega)
      simp only [w, Nat.sub_sub] at he ⊢
      exact he
  have hc := hg.safe w rfl hm
  change avoid g r z (x+g.future-(g.future+g.u)) = 0 ∨
    avoid g r z (x+g.future-(g.future+g.v)) = 0 at hc
  rwa [show x+g.future-(g.future+g.u) = x-g.u by omega,
    show x+g.future-(g.future+g.v) = x-g.v by omega] at hc

private theorem legal_avoid (h : Empty g A B r) (hg : Ready g)
    (ha : A + g.past ≤ n) (hb : z + g.future ≤ B) (hs : g.start ≤ n+g.future)
    (he : a + g.v = n+1) (hv : g.v ≤ a) : Legal g.u g.v a (avoid g r z) := by
  refine ⟨?_, fun i hi _ => avoid_small hg (by omega)⟩
  intro m hm
  rw [avoid, ite_eq_left ⟨hg.valid.1, hg.valid.2.1, show g.v ≤ m by omega⟩]
  dsimp only
  apply ite_eq_right
  rintro ⟨hl, hr, hx⟩
  have hz := (mex_eq_zero_iff _).mp hx
  rcases h.blocked hg (x := m) (by omega) (by omega) hr (by omega) hl with ht | ht
  · exact hz (by simp [ht])
  · exact hz (by simp [ht])

/-- One legal guess has a zero at every selected position. The second
one never has a zero there, even when the actual value is zero. -/
theorem Empty.separate (h : Empty g A B r) (hg : Ready g)
    (ha : A + g.past ≤ n) (hb : n + 5*k + g.future ≤ B) (hr : n%5 = r%5)
    (hs : g.start ≤ n+g.future) (hv : 2*g.v ≤ n+1) :
    ∃ a f p, a+g.v = n+1 ∧ Legal g.u g.v a f ∧ Legal g.u g.v a p ∧
      ∀ j, j ≤ k → f (n+5*j) = 0 ∧ p (n+5*j) ≠ 0 := by
  let a := n+1-g.v
  have hu := hg.valid.1
  have hv' := hg.valid.2.1
  have he : a+g.v = n+1 := by unfold a; omega
  have hv₀ : g.v ≤ a := by omega
  have hf := guess_legal hu hv' hv₀ (by decide : 0 ≤ 1)
  have h₀ : guess g.u g.v a 0 n = 0 := by rw [guess, ite_eq_right (by omega)]
  refine ⟨a, guess g.u g.v a 0, avoid g r (n+5*k), he, hf,
    legal_avoid h hg ha hb hs he hv₀, ?_⟩
  intro j hj
  refine ⟨?_, avoid_nonzero (by omega) (by omega)⟩
  rw [show 5*j = j*(g.u+g.v) by rw [hg.sum, Nat.mul_comm]]
  apply propagate hu hv' hf.1 (by omega) h₀
  intro i hi hi'
  rw [hg.sum]
  exact h.free hg (by omega) (by omega) (by omega)

theorem Empty.bound (h : Empty g A B r) (hg : Ready g)
    (ha : A + g.past ≤ n) (hb : n + 5*k + g.future ≤ B) (hr : n%5 = r%5)
    (hs : g.start ≤ n+g.future) (hv : 2*g.v ≤ n+1) (hc : PaperBound g.u g.v c) :
    5*k + g.v ≤ c := by
  obtain ⟨a, f, p, he, hf, hp, hd⟩ := h.separate hg ha hb hr hs hv
  obtain ⟨hz, hn⟩ := hd k (Nat.le_refl _)
  by_cases ht : a+c ≤ n+5*k
  · exact False.elim (hn ((hc.tail hg.valid.1 hg.valid.2.1 hp hf ht).trans hz))
  · omega

/-! ## The actual centre track is constant -/

private theorem real_reaches (h : Empty g A B r) (hg : Ready g)
    (ha : A ≤ m) (hb : n ≤ B) (hle : m ≤ n) (hr : m%5 = r%5)
    (hn : n%5 = r%5) (hz : value g.u g.v m = 0) : value g.u g.v n = 0 := by
  have aux (i : Nat) (hi : m+5*i ≤ n) : value g.u g.v (m+5*i) = 0 := by
    induction i with
    | zero => simpa using hz
    | succ i ih =>
      rw [show m + 5*(i+1) = m+5*i+(g.u+g.v) by rw [hg.sum]; omega]
      apply (real_step hg.valid.1 hg.valid.2.1 (ih (by omega))).2.2.mpr
      rw [hg.sum]
      exact h.free hg (by omega) (by omega) (by omega)
  have he : m+5*((n-m)/5) = n := by omega
  exact he ▸ aux ((n-m)/5) (by omega)

/-- There can be no first zero at an interior centre if the preceding
centre is nonzero. For this direction the actual trajectory, stopped
just before the proposed first zero, supplies the candidate. -/
theorem Empty.step_iff (h : Empty g A B r) (hg : Ready g)
    (ha : A + g.past ≤ x) (hb : x + g.future ≤ B) (hr : x%5 = r%5)
    (hs : g.start ≤ x + g.future) :
    value g.u g.v x = 0 ↔ value g.u g.v (x-5) = 0 := by
  have hf := hg.valid.2.2.2.1
  have hp := hg.valid.2.2.1
  have hpa := hg.valid.2.2.2.2
  have hv := hg.valid.2.1
  have hu := hg.valid.1
  unfold Config.span at hp
  constructor
  · intro hz
    apply Classical.byContradiction
    intro hn
    let w : Window := ⟨g, x+g.future, fun i => i < x ∧ value g.u g.v i = 0⟩
    have hm : Model w := by
      refine ⟨hg.valid, hs, model_empty h hg ha hb hr, ?_, ?_⟩
      · intro t ht ht₅
        change g.future ≤ t ∧ t ≤ g.past+g.future at ht
        change ¬(x+g.future-t < x ∧ value g.u g.v (x+g.future-t) = 0)
        rintro ⟨hlt, h₀⟩
        exact hn (real_reaches h hg (by omega) (by omega) (by omega) (by omega)
          (by omega) h₀)
      · intro t ht ht₅
        change g.future ≤ t ∧ t ≤ g.past+g.future at ht
        have hl : x+g.future-t < x := by omega
        have he := real_zero_iff hu hv (m := x+g.future-t) (by omega)
        simp only [w, hl, show x+g.future-(t+g.v) < x by omega,
          show x+g.future-(t+g.u) < x by omega, true_and, Nat.sub_sub] at he ⊢
        exact he
    have hc := hg.safe w rfl hm
    change (x+g.future-(g.future+g.u) < x ∧ value g.u g.v (x+g.future-(g.future+g.u)) = 0) ∨
      (x+g.future-(g.future+g.v) < x ∧ value g.u g.v (x+g.future-(g.future+g.v)) = 0) at hc
    rw [show x+g.future-(g.future+g.u) = x-g.u by omega,
      show x+g.future-(g.future+g.v) = x-g.v by omega] at hc
    rcases hc with ⟨_, h₁⟩ | ⟨_, h₂⟩
    · exact sub_u_ne hu (by omega) hz h₁
    · exact sub_v_ne (by omega) (by omega) hz h₂
  · intro hz
    have h₁ := (real_step hu hv hz).2.2
    rw [hg.sum, show x-5+5 = x by omega] at h₁
    exact h₁.mpr (h.free hg (by omega) (by omega) hr)

/-- This is information about the true game, in addition to the
disagreement between two guessed trajectories. -/
theorem Empty.constant (h : Empty g A B r) (hg : Ready g)
    (ha : A + g.past ≤ n) (hb : n + 5*k + g.future ≤ B) (hr : n%5 = r%5)
    (hs : g.start ≤ n+g.future) :
    value g.u g.v (n+5*k) = 0 ↔ value g.u g.v n = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h.step_iff hg (x := n+5*(k+1)) (by omega) hb (by omega) (by omega)]
    rw [show n+5*(k+1)-5 = n+5*k by omega]
    exact ih (by omega)

private theorem length_bound (h : Empty g A B r) (hg : Ready g)
    (hs : g.start ≤ A + g.span) (hv : 2*g.v ≤ A + g.past+1)
    (hc : PaperBound g.u g.v c) :
    B + g.v ≤ A + c + g.span + 8 := by
  unfold Config.span at hs ⊢
  let n := A + g.past + (r+5-(A+g.past)%5)%5
  have hn : A+g.past ≤ n ∧ n ≤ A+g.past+4 := by unfold n; omega
  have hr : n%5 = r%5 := by unfold n; omega
  by_cases he : n+g.future ≤ B
  · have ht := h.bound hg hn.1 (k := (B-n-g.future)/5)
      (by omega) hr (by omega) (by omega) hc
    omega
  · have := hc.1
    omega

/-- The longest input interval is on the half scale, of length about
half the output interval. Only constant margins are lost. -/
theorem bound14 (h : Empty cfg14 A B r) (ha : 34 ≤ A) (hc : PaperBound 1 4 c) :
    B ≤ A + c + 379 := by
  have hs : cfg14.start ≤ A + cfg14.span := by change 409 ≤ A+375; omega
  have hv : 2*cfg14.v ≤ A + cfg14.past + 1 := by change 8 ≤ A+150+1; omega
  have ht := length_bound h ready14 hs hv hc
  change B + 4 ≤ A + c + 375 + 8 at ht
  omega

theorem bound23 (h : Empty cfg23 A B r) (ha : 6 ≤ A) (hc : PaperBound 2 3 c) :
    B ≤ A + c + 195 := by
  have hs : cfg23.start ≤ A + cfg23.span := by change 196 ≤ A+190; omega
  have hv : 2*cfg23.v ≤ A + cfg23.past + 1 := by change 6 ≤ A+90+1; omega
  have ht := length_bound h ready23 hs hv hc
  change B + 3 ≤ A + c + 190 + 8 at ht
  omega

end IMark.Long.Amplification
