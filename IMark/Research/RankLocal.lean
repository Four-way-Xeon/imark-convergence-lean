import IMark.Research.RankCuts

/-!
# Three local restrictions for the {1,4} zero sequence

A zero forbids its successor. The values one and five modulo six have
no division moves. Together these facts rule out two short gaps, and
also link the half- and third-size rows at a shared division follower.
-/

namespace IMark.Long.Rank.Local

private def Z (n : Nat) := value 1 4 n = 0

private theorem initial : Z 0 := by
  unfold Z
  rw [value_eq, mex_eq_zero_iff]
  simp [moves, IMark.moves, divisions]

private theorem next {n : Nat} (h : Z n) : ¬ Z (n+1) := by
  unfold Z at *
  rw [value_eq 1 4 (n+1), mex_eq_zero_iff]
  apply not_not_intro
  apply List.mem_map.mpr
  refine ⟨n, ?_, h⟩
  simp [moves, IMark.moves]
  split <;> simp

private theorem cover {n : Nat} (hn : 4 ≤ n) (h : ¬ Z n) (h1 : ¬ Z (n-1)) :
    Z (n-4) ∨ (n % 2 = 0 ∧ Z (n/2)) ∨ (n % 3 = 0 ∧ Z (n/3)) := by
  unfold Z at *
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 n (by omega),
    mex_eq_zero_iff] at h
  have hh := Classical.byContradiction h
  simp only [List.mem_cons] at hh
  obtain ha | hb | hc := hh
  · exact Or.inl ha.symm
  · exact False.elim (h1 hb.symm)
  · obtain ⟨q, hq, eq⟩ := List.mem_map.mp hc
    obtain ⟨d, hd, _, _, he, rfl⟩ := mem_divisions.mp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inr (Or.inl ⟨by omega, eq⟩)
    · exact Or.inr (Or.inr ⟨by omega, eq⟩)

private theorem by_two {n : Nat} (hn : 4 ≤ n) (h3 : n % 3 ≠ 0)
    (h : ¬ Z n) (h1 : ¬ Z (n-1)) (h4 : ¬ Z (n-4)) : Z (n/2) := by
  rcases cover hn h h1 with e | e | e
  · exact False.elim (h4 e)
  · exact e.2
  · exact False.elim (h3 e.1)

private theorem by_three {n : Nat} (hn : 4 ≤ n) (h2 : n % 2 ≠ 0)
    (h : ¬ Z n) (h1 : ¬ Z (n-1)) (h4 : ¬ Z (n-4)) : Z (n/3) := by
  rcases cover hn h h1 with e | e | e
  · exact False.elim (h4 e)
  · exact False.elim (h2 e.1)
  · exact e.2

private theorem odd {n : Nat} (hn : 4 ≤ n) (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0)
    (h : ¬ Z n) (h1 : ¬ Z (n-1)) : Z (n-4) := by
  rcases cover hn h h1 with e | e | e
  · exact e
  · exact False.elim (h2 e.1)
  · exact False.elim (h3 e.1)

/-- Five consecutive nonzeros cannot end in residue four modulo six. -/
private theorem five {n : Nat} (hn : n % 6 = 4) (h : ¬ Z n)
    (h1 : ¬ Z (n-1)) (h2 : ¬ Z (n-2)) (h3 : ¬ Z (n-3)) (h4 : ¬ Z (n-4)) : False := by
  have low : 7 ≤ n := by
    by_cases h' : n = 4
    · subst n
      exact False.elim (h4 initial)
    omega
  have z7 := odd (n := n-3) (by omega) (by omega) (by omega) h3 h4
  have h6 := next z7
  rw [show n-3-4+1 = n-6 by omega] at h6
  have z2 := by_two (n := n-2) (by omega) (by omega) h2 h3 h6
  have z0 := by_two (n := n) (by omega) (by omega) h h1 h4
  exact next z2 (by rwa [show (n-2)/2 + 1 = n/2 by omega])

/-- At residue three, four nonzeros six through three positions back
force a zero among the current and immediately preceding positions. -/
private theorem seven {n : Nat} (hn : n % 6 = 3) (low : 6 ≤ n) (h : ¬ Z n)
    (h1 : ¬ Z (n-1)) (h3 : ¬ Z (n-3)) (h4 : ¬ Z (n-4))
    (h5 : ¬ Z (n-5)) (h6 : ¬ Z (n-6)) : False := by
  have z8 := odd (n := n-4) (by omega) (by omega) (by omega) h4 h5
  have h7 := next z8
  rw [show n-4-4+1 = n-7 by omega] at h7
  have h9 : ¬ Z (n-9) := fun z => next z (by rwa [show n-9+1 = n-4-4 by omega])
  have z2 := by_two (n := n-5) (by omega) (by omega) h5 h6 h9
  have z3 := by_three (n := n) (by omega) (by omega) h h1 h4
  rcases cover (n := n-3) (by omega) h3 h4 with e | e | e
  · exact h7 e
  · exact next z2 (by rw [show (n-5)/2 + 1 = (n-3)/2 by omega]; exact e.2)
  · exact next e.2 (by rwa [show (n-3)/3 + 1 = n/3 by omega])

/-- The shared sixth-size follower cannot be zero if the half is zero. -/
private theorem joint {m : Nat} (hm : m % 18 = 6) (hy : Z (m/2))
    (h : ¬ Z (m/3)) (h1 : ¬ Z (m/3-1)) (h2 : ¬ Z (m/3-2)) : False := by
  have low : 5 ≤ m/3 := by
    by_cases he : m = 6
    · exact False.elim (h2 (he ▸ initial))
    omega
  have z5 := odd (n := m/3-1) (by omega) (by omega) (by omega) h1 h2
  have h4 := next z5
  rw [show m/3-1-4+1 = m/3-4 by omega] at h4
  have z6 := by_two (n := m/3) (by omega) (by omega) h h1 h4
  unfold Z at hy z6
  rw [value_eq 1 4 (m/2), mex_eq_zero_iff] at hy
  apply hy
  apply List.mem_map.mpr
  refine ⟨_, ?_, z6⟩
  rw [moves, IMark.moves, ite_eq_left (by omega), ite_eq_left (by omega)]
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact mem_divisions.mpr ⟨3, by simp, by omega, by omega, by omega, by omega⟩

/-- A reverse list of observed upstream outputs. Only absent zero values
are needed, so treating an unknown observation as unconstrained suffices. -/
private def Prior (n : Nat) (w : List Bool) : Prop :=
  ∀ j, w[j]? = some false → j < n ∧ ¬ Z (n - (j+1))

def History (u v m : Nat) (w t : List Bool) : Prop :=
  u = 1 → v = 4 → Prior ((m+1)/2) w ∧ Prior ((m+2)/3) t

theorem empty (u v m : Nat) : History u v m [] [] := by
  simp [History, Prior]

def record (d r : Nat) (e : Bool) (w : List Bool) : List Bool :=
  if r % d = 0 then e :: w else w

private theorem push {m d r : Nat} {w : List Bool} (hd : d = 2 ∨ d = 3)
    (hr : r % 36 = m % 36) (h : Prior ((m+d-1)/d) w) :
    Prior ((m+1+d-1)/d)
      (record d r (decide (m % d = 0) && bit 0 (value 1 4) (m/d)) w) := by
  unfold record
  split
  · rename_i ht
    have hq : m % d = 0 := by rcases hd with rfl | rfl <;> omega
    intro j hj
    cases j with
    | zero =>
      simp [hq, bit] at hj
      rw [show (m+1+d-1)/d - (0+1) = m/d by rcases hd with rfl | rfl <;> omega]
      exact ⟨by rcases hd with rfl | rfl <;> omega, hj⟩
    | succ i =>
      have hi := h i (by simpa using hj)
      rw [show (m+1+d-1)/d - (i+1+1) = (m+d-1)/d - (i+1) by
        rcases hd with rfl | rfl <;> omega]
      exact ⟨by rcases hd with rfl | rfl <;> omega, hi.2⟩
  · rw [show (m+1+d-1)/d = (m+d-1)/d by rcases hd with rfl | rfl <;> omega]
    exact h

theorem update {u v m r : Nat} {w t : List Bool}
    (hr : r % 36 = m % 36) (h : History u v m w t) :
    History u v (m+1)
      (record 2 r (decide (m % 2 = 0) && bit 0 (value u v) (m/2)) w)
      (record 3 r (decide (m % 3 = 0) && bit 0 (value u v) (m/3)) t) := by
  rintro rfl rfl
  obtain ⟨hy, hz⟩ := h rfl rfl
  exact ⟨push (d := 2) (Or.inl rfl) hr hy, push (d := 3) (Or.inr rfl) hr hz⟩

private def absent (w : List Bool) (i : Nat) := decide (w[i]? = some false)

/-- Prune only the three forbidden configurations proved above. -/
def reject (u v r : Nat) (y z : Bool) (w t : List Bool) : Bool :=
  u == 1 && v == 4 &&
  ((r % 12 == 8 && !y && absent w 0 && absent w 1 && absent w 2 && absent w 3) ||
   (r % 12 == 6 && !y && absent w 0 && absent w 2 && absent w 3 &&
     absent w 4 && absent w 5) ||
   (r % 18 == 6 && y && !z && absent t 0 && absent t 1))

theorem allowed {u v m r : Nat} {w t : List Bool}
    (hr : r % 36 = m % 36) (h : History u v m w t) :
    reject u v r
      (decide (m % 2 = 0) && bit 0 (value u v) (m/2))
      (decide (m % 3 = 0) && bit 0 (value u v) (m/3)) w t = false := by
  apply Bool.eq_false_iff.mpr
  intro err
  simp only [reject, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, absent,
    decide_eq_true_eq, Bool.not_eq_true'] at err
  obtain ⟨⟨rfl, rfl⟩, bad⟩ := err
  obtain ⟨hw, ht⟩ := h rfl rfl
  rcases bad with (⟨⟨⟨⟨⟨h8, hy⟩, h0⟩, h1⟩, h2⟩, h3⟩ |
    ⟨⟨⟨⟨⟨⟨h6, hy⟩, h0⟩, h2⟩, h3⟩, h4⟩, h5⟩) | ⟨⟨⟨⟨h6, hy⟩, hz⟩, h0⟩, h1⟩
  · simp [show m % 2 = 0 by omega, bit] at hy
    rw [show (m+1)/2 = m/2 by omega] at hw
    exact five (n := m/2) (by omega) hy (hw _ h0).2 (hw _ h1).2 (hw _ h2).2 (hw _ h3).2
  · simp [show m % 2 = 0 by omega, bit] at hy
    rw [show (m+1)/2 = m/2 by omega] at hw
    have := (hw _ h5).1
    exact seven (n := m/2) (by omega) (by omega) hy (hw _ h0).2
      (hw _ h2).2 (hw _ h3).2 (hw _ h4).2 (hw _ h5).2
  · simp [show m % 3 = 0 by omega, bit] at hz
    rw [show (m+2)/3 = m/3 by omega] at ht
    have hy' : value 1 4 (m/2) = 0 := of_decide_eq_true hy.2
    exact joint (m := m) (by omega) hy' hz (ht _ h0).2 (ht _ h1).2

end IMark.Long.Rank.Local
