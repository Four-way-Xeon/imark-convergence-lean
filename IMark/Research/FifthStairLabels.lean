import IMark.Research.FifthStairModel

/-!
# The letters immediately before the three kinds of staircase markers

Appending a digit preserves a small set of possible parent letters.
The adjacency theorem then restricts the rows to the left of that
parent. Only the eleven-entry window at divisor six needs two such
rows. For larger divisors, periodicity of the end of each digit row
reduces the calculation to the rows of lengths 11, 16 and 21.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k p m j i : Nat}

private theorem initial_digit (hi : i < d t k) :
    letter t k i = child t 0 i := by
  simpa only [Nat.mul_zero, Nat.zero_add, zero] using at_digit (t := t) (k := k) 0 hi

private theorem parent (c h : Nat) (hj : j < 6) (P : Letter → Prop)
    (start : P (letter t k c)) (keep : ∀ r, P r → P (child t r j)) :
    ∃ p, c ≤ p ∧ P (letter t k p) ∧ index (d t k) j c h = d t k * p + j := by
  have hd := large t k
  induction h with
  | zero => exact ⟨c, Nat.le_refl _, start, rfl⟩
  | succ h ih =>
    obtain ⟨q, hq, hr, e⟩ := ih
    refine ⟨index (d t k) j c h, ?_, ?_, rfl⟩
    · have := Nat.le_mul_of_pos_left q (by omega : 0 < d t k)
      omega
    · rw [e, at_digit q (by omega)]
      exact keep _ hr

/-- Read digit i relative to a window starting m places before the
parent's first child. The parent is r, its two predecessors are s and a. -/
private def entry (t : Kind) (D : Nat) (a s r : Letter) (m i : Nat) :=
  if m ≤ i then out t (child t r (i-m))
  else if m ≤ D+i then out t (child t s (D+i-m))
  else out t (child t a (D+D+i-m))

private theorem trim (a s r : Letter) (hm : m ≤ 8) :
    entry t (d t k) a s r m i = entry t (d t (min k 2)) a s r m i := by
  by_cases short : k ≤ 2
  · rw [Nat.min_eq_left short]
  rw [Nat.min_eq_right (by omega : 2 ≤ k)]
  cases e : small t with
  | true => simp only [d, e, ↓reduceIte]
  | false =>
    have hi : 11 ≤ 11+5*k+i-m := by omega
    have hs : slot (11+5*k+i-m) = slot (11+5*2+i-m) := by
      unfold slot
      split <;> split <;> omega
    simp only [d, e, Bool.false_eq_true, ↓reduceIte, entry,
      ite_eq_left (by omega : m ≤ 11+5*k+i), ite_eq_left (by omega : m ≤ 11+5*2+i),
      child, hs]

private theorem window (hp : 0 < p) (hm : m ≤ 8) (hj : j < 6)
    (room : d t k < m → 2 ≤ p) (hi : i < m+j) :
    out t (letter t k (d t k*p+j-(m+j)+i)) =
      entry t (d t (min k 2)) (letter t k (p-2)) (letter t k (p-1)) (letter t k p) m i := by
  rw [← trim _ _ _ hm]
  have hd := large t k
  have fit : m ≤ d t k*p := by
    by_cases lt : d t k < m
    · have := Nat.mul_le_mul_left (d t k) (room lt)
      omega
    · exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)
  unfold entry
  split
  · rw [show d t k*p+j-(m+j)+i = d t k*p+(i-m) by omega, at_digit p (by omega)]
  split
  · have e : d t k*p+j-(m+j)+i = d t k*(p-1)+(d t k+i-m) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have := Nat.le_mul_of_pos_right (d t k) hp
      omega
    rw [e, at_digit (p-1) (by omega)]
  have hp' := room (by omega)
  have e : d t k*p+j-(m+j)+i = d t k*(p-2)+(d t k+d t k+i-m) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_two]
    have := Nat.mul_le_mul_left (d t k) hp'
    omega
  rw [e, at_digit (p-2) (by omega)]

private theorem previous (hp : 0 < p) :
    adjacent t (letter t k (p-1)) (letter t k p) = true := by
  simpa only [Nat.sub_add_cancel hp] using links t k (p-1)

private theorem row14 : ∀ t : Kind, u t = 1 →
    child t 0 2 = 2 ∧ child t 0 5 = 2 ∧ child t 2 1 = 2 := by decide +kernel

private theorem row8 : ∀ t : Kind, u t = 2 →
    let r : Letter := if small t then 5 else 1
    child t 0 1 = 1 ∧ child t 0 5 = r ∧ child t 1 3 = r ∧ child t r 3 = r :=
  by decide +kernel

private theorem row11 : ∀ t : Kind, u t = 2 →
    child t 0 3 = 3 ∧ child t 3 3 = 3 ∧
    (small t = true → child t (child t 0 1) 1 = 3) ∧
    (small t = false → child t 0 7 = 3) := by decide +kernel

private theorem table14 : ∀ t : Kind, u t = 1 →
    ∀ s : Letter, adjacent t s 2 = true → ∀ l : Fin 3, ∀ a : Letter, ∀ i : Fin 6,
    entry t (d t l.val) a s 2 5 i.val = ([0,1,2,0,1,2] : List Nat)[i.val]! :=
  by decide +kernel

private theorem table8 : ∀ t : Kind, u t = 2 →
    ∀ r : Letter, (r = 1 ∨ r = (if small t then 5 else 1)) →
    ∀ s : Letter, adjacent t s r = true → ∀ l : Fin 3, ∀ a : Letter, ∀ i : Fin 8,
    entry t (d t l.val) a s r 5 i.val = ([0,1,1,2,0,3,1,1] : List Nat)[i.val]! :=
  by decide +kernel

private theorem table11 : ∀ t : Kind, u t = 2 →
    ∀ s : Letter, adjacent t s 3 = true → ∀ a : Letter, adjacent t a s = true →
    ∀ l : Fin 3, ∀ i : Fin 11,
    let z : Nat := if small t = true ∧ s = 2 then 2 else 1
    entry t (d t l.val) a s 3 8 i.val = ([0,2,z,1,0,0,2,1,3,0,0] : List Nat)[i.val]! :=
  by decide +kernel

theorem label14 (t : Kind) (k c h : Nat) (ht : u t = 1) (hc : c = 2 ∨ c = 5) :
    let q := index (d t k) 1 c h
    letter t k q = 2 ∧ ∀ i, i < 6 →
      out t (letter t k (q-6+i)) = ([0,1,2,0,1,2] : List Nat)[i]! := by
  have hd := large t k
  obtain ⟨a,b,next⟩ := row14 t ht
  have start : letter t k c = 2 := by
    rw [initial_digit (by omega)]
    rcases hc with rfl|rfl
    · exact a
    · exact b
  obtain ⟨p,hp,r,e⟩ := parent c h (j := 1) (by decide) (fun z => z = 2) start
    (by rintro _ rfl; exact next)
  have prev := previous (t := t) (k := k) (p := p) (by omega)
  rw [r] at prev
  dsimp only
  rw [e]
  refine ⟨by rw [at_digit p (by omega), r, next], ?_⟩
  intro i hi
  rw [window (p := p) (m := 5) (j := 1) (by omega) (by decide) (by decide)
    (by omega) hi, r]
  exact table14 t ht _ prev ⟨min k 2, by omega⟩ _ ⟨i,hi⟩

theorem label8 (t : Kind) (k c h : Nat) (ht : u t = 2) (hc : c = 1 ∨ c = 5) :
    let q := index (d t k) 3 c h
    letter t k q = (if small t then 5 else 1) ∧ ∀ i, i < 8 →
      out t (letter t k (q-8+i)) = ([0,1,1,2,0,3,1,1] : List Nat)[i]! := by
  have hd := large t k
  let target : Letter := if small t then 5 else 1
  obtain ⟨a,b,left,right⟩ := row8 t ht
  have start : letter t k c = 1 ∨ letter t k c = target := by
    rw [initial_digit (by omega)]
    rcases hc with rfl|rfl
    · exact Or.inl a
    · exact Or.inr b
  have step (z : Letter) (hz : z = 1 ∨ z = target) : child t z 3 = target := by
    rcases hz with rfl|rfl
    · exact left
    · exact right
  obtain ⟨p,hp,r,e⟩ := parent c h (j := 3) (by decide) (fun z => z = 1 ∨ z = target)
    start (fun z hz => Or.inr (step z hz))
  have prev := previous (t := t) (k := k) (p := p) (by omega)
  dsimp only
  rw [e]
  refine ⟨by rw [at_digit p (by omega)]; exact step _ r, ?_⟩
  intro i hi
  rw [window (p := p) (m := 5) (j := 3) (by omega) (by decide) (by decide)
    (by omega) hi]
  exact table8 t ht _ r _ prev ⟨min k 2, by omega⟩ _ ⟨i,hi⟩

theorem label11 (t : Kind) (k c h : Nat) (ht : u t = 2) (hc : c = 3 ∨ c = 7) :
    let q := index (d t k) 3 c h
    letter t k q = 3 ∧ ∃ z : Nat, (z = 1 ∨ z = 2) ∧ ∀ i, i < 11 →
      out t (letter t k (q-11+i)) = ([0,2,z,1,0,0,2,1,3,0,0] : List Nat)[i]! := by
  have hd := large t k
  obtain ⟨a,next,six,big⟩ := row11 t ht
  have start : letter t k c = 3 := by
    rcases hc with rfl|rfl
    · rw [initial_digit (by omega), a]
    cases hsmall : small t with
    | false =>
      have large' : 7 < d t k := by simp [d,hsmall]; omega
      rw [initial_digit large', big hsmall]
    | true =>
      have seven : 7 = d t k*1+1 := by simp [d,hsmall]
      rw [seven, at_digit 1 (by omega), initial_digit (by omega), six hsmall]
  obtain ⟨p,hp,r,e⟩ := parent c h (j := 3) (by decide) (fun z => z = 3) start
    (by rintro _ rfl; exact next)
  have prev := previous (t := t) (k := k) (p := p) (by omega)
  rw [r] at prev
  have prev' : adjacent t (letter t k (p-2)) (letter t k (p-1)) = true := by
    rw [show p-2 = p-1-1 by omega]
    exact previous (by omega)
  dsimp only
  rw [e]
  refine ⟨by rw [at_digit p (by omega), r, next],
    if small t = true ∧ letter t k (p-1) = 2 then 2 else 1, by split <;> simp, ?_⟩
  intro i hi
  rw [window (p := p) (m := 8) (j := 3) (by omega) (by decide) (by decide)
    (by omega) hi, r]
  exact table11 t ht _ prev _ prev' ⟨min k 2, by omega⟩ ⟨i,hi⟩

end IMark.Driven.Fifth.Stair
