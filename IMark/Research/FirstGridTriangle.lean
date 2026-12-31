import IMark.Research.FirstGridCommon

/-!
# A forced transition among twenty quotient rows

A row and its projections by two and three form a triangle. If all
rows were dense or dry on a long interval, every triangle would have
exactly one dense vertex. Three dry vertices leave one progression
unblocked. Two dense projections leave two incompatible progressions
unblocked, even when both projections have holes. The two remaining
cases are ruled out locally.

The triangle constraint has only three possible patterns on this finite
grid. Each contains a translated copy of the forbidden configuration.
-/

namespace IMark.Long.FirstGrid

open Tracks

variable {u v q A B d m n c : Nat}

/-- Either member of the pair excludes a zero at the intervening
position two or three steps past the first member. -/
theorem DenseAt.exclude (g : Rank.Star u v) (h : DenseAt u v q A B d) (hd : 0 < d)
    (hl : A+d*4 ≤ d*m) (hu : d*m ≤ B)
    (hm : m%5 = (phase q d+u)%5 ∨ m%5 = (phase q d+v)%5) : ¬ Z u v m := by
  have big := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_add_left (d*4) A) hl) hd
  have pos := g.pos
  unfold Rank.Star at g
  have step (i : Nat) (hi : i = u ∨ i = v) (h₅ : (m-i)%5 = phase q d%5) : ¬ Z u v m := by
    have eq : d*(m-i) + d*i = d*m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have := Nat.mul_le_mul_left d (show i ≤ 4 by omega)
    rcases h (m-i) h₅ (by omega) (by omega) with hz|hz
    · rcases hi with rfl|rfl
      · exact fun z => add_u_ne pos.1 hz (by rw [Nat.sub_add_cancel (by omega : i ≤ m)]; exact z)
      exact fun z => add_v_ne (by omega) hz (by rw [Nat.sub_add_cancel (by omega : i ≤ m)]; exact z)
    · intro z
      rcases hi with rfl|rfl
      · exact add_v_ne (by omega) z (by rwa [show m+v = m-i+5 by omega])
      exact add_u_ne (by omega) z (by rwa [show m+u = m-i+5 by omega])
  rcases hm with a|a
  · exact step u (.inl rfl) (by omega)
  exact step v (.inr rfl) (by omega)

private theorem two_free (g : Rank.Star u v) (hd : 0 < d) (half : DenseAt u v q A B (d*2)) (third : DenseAt u v q A B (d*3))
    (hl : A+d*12 ≤ d*m) (hu : d*m ≤ B) (hm : m%5 = (phase q d+(3-u))%5 ∨ m%5 = (phase q d+(2+u))%5) :
    0 ∉ divValues u v m := by
  have g₂ := g
  unfold Rank.Star at g₂
  have h₂ := phase_mul q d 2 (by decide)
  have h₃ := phase_mul q d 3 (by decide)
  intro hit
  rcases gate_cases hit with ⟨he,hz⟩|⟨he,hz⟩
  · have e : d*2*(m/2) = d*m := by rw [Nat.mul_assoc,Nat.mul_div_cancel' he]
    exact half.exclude g (by omega) (m := m/2) (by omega) (by omega) (by omega) hz
  · have e : d*3*(m/3) = d*m := by rw [Nat.mul_assoc,Nat.mul_div_cancel' he]
    exact third.exclude g (by omega) (m := m/3) (by omega) (by omega) (by omega) hz

private theorem one_free (half : DryAt u v q A B (d*2)) (third : DryAt u v q A B (d*3))
    (hl : A ≤ d*m) (hu : d*m ≤ B) (hm : m%5 = phase q d%5) : 0 ∉ divValues u v m := by
  have h₂ := phase_mul q d 2 (by decide)
  have h₃ := phase_mul q d 3 (by decide)
  intro hit
  rcases gate_cases hit with ⟨he,hz⟩|⟨he,hz⟩
  · have e : d*2*(m/2) = d*m := by rw [Nat.mul_assoc,Nat.mul_div_cancel' he]
    exact half (m/2) (by omega) (by omega) (by omega) hz
  · have e : d*3*(m/3) = d*m := by rw [Nat.mul_assoc,Nat.mul_div_cancel' he]
    exact third (m/3) (by omega) (by omega) (by omega) hz

private theorem place (q : Nat) (hd : 0 < d) (hw : A+d*(c+40) ≤ B) :
    ∃ n, n%5 = phase q d%5 ∧ 20 ≤ n ∧ ∀ m, n ≤ m → m ≤ n+c+10 → A+d*12 ≤ d*m ∧ d*m ≤ B := by
  let n := A/d+20+(phase q d%5+5-(A/d+20)%5)%5
  have low₀ : 20 ≤ A/d+20 := Nat.le_add_left _ _
  refine ⟨n,by unfold n; omega,Nat.le_trans low₀ (by unfold n; omega),?_⟩
  intro m hl hu
  have t := Nat.lt_mul_div_succ A hd
  have low := Nat.mul_le_mul_left d (show A/d+1+12 ≤ m by unfold n at *; omega)
  have high := Nat.mul_le_mul_left d (show m ≤ A/d+(c+40) by unfold n at *; omega)
  have := Nat.mul_div_le A d
  rw [Nat.mul_add d (A/d+1)] at low
  rw [Nat.mul_add d (A/d)] at high
  omega

/-- A quantitative extension of the two full progression test.
Both projections can omit every second entry. -/
theorem not_both_dense_at (g : Rank.Star u v) (hc : PaperBound u v c) (hd : 0 < d)
    (hw : A+d*(c+40) ≤ B) (x : DenseAt u v q A B (d*2)) (y : DenseAt u v q A B (d*3)) : False := by
  obtain ⟨n,h₅,big,inside⟩ := place q hd hw
  let k := (c+2)/5
  have eq : u+v = 5 := by unfold Rank.Star at g; omega
  have free (m : Nat) (hl : n ≤ m) (hu : m ≤ n+c+10) (hm : m%5 = (phase q d+(3-u))%5 ∨ m%5 = (phase q d+(2+u))%5) :=
    two_free g hd x y (inside _ hl hu).1 (inside _ hl hu).2 hm
  have pos := g.pos
  unfold Rank.Star at g
  have cut := twin_bound pos.1 pos.2 hc (n := n+(3-u)) (s := 2*u-1) (k := k)
    (by omega) (by omega)
    (fun j hj hk => by rw [eq]; exact free _ (by omega) (by unfold k at hk; omega) (by omega))
    (fun j hj hk => by rw [eq]; exact free _ (by omega) (by unfold k at hk; omega) (by omega))
  rw [eq] at cut
  unfold k at cut
  omega

theorem not_all_dry_at (g : Rank.Star u v) (hc : PaperBound u v c) (hd : 0 < d)
    (hw : A+d*(c+40) ≤ B) (h : DryAt u v q A B d)
    (x : DryAt u v q A B (d*2)) (y : DryAt u v q A B (d*3)) : False := by
  obtain ⟨n,h₅,big,inside⟩ := place q hd hw
  let k := (c+2)/5
  have eq : u+v = 5 := by unfold Rank.Star at g; omega
  have free (m : Nat) (hl : n ≤ m) (hu : m ≤ n+c+10) (hm : m%5 = phase q d%5) :=
    one_free x y (Nat.le_trans (Nat.le_add_right _ _) (inside _ hl hu).1) (inside _ hl hu).2 hm
  have stop := inside (n+k*5) (by omega) (by unfold k; omega)
  have pos := g.pos
  unfold Rank.Star at g
  have cut := track_bound pos.1 pos.2 hc (n := n) (k := k) (by omega)
    (fun j hj hk => by rw [eq]; exact free _ (by omega) (by unfold k at hk; omega) (by omega))
    (by rw [eq]; exact h _ (by omega) (by omega) stop.2)
  rw [eq] at cut
  unfold k at cut
  omega

/-- The vertices used in the finite test. -/
def divisors : List Nat := [1, 2, 3, 4, 6, 9, 8, 12, 18, 27, 16, 24, 36, 54, 81, 32, 48, 72, 108, 162]

private def roots : List Nat := [1, 2, 3, 4, 6, 9, 8, 12, 18, 27, 16, 24, 36, 54]

private def Triangle (f : Nat → Prop) (d : Nat) : Prop :=
  (f d ∨ f (d*2) ∨ f (d*3)) ∧ (f d → ¬f (d*2)) ∧
  (f d → ¬f (d*3)) ∧ (f (d*2) → ¬f (d*3))

private def Configuration (f : Nat → Prop) (d : Nat) : Prop :=
  ¬ f (d*1) ∧ f (d*2) ∧ ¬ f (d*3) ∧ ¬ f (d*4) ∧ ¬ f (d*6) ∧ ¬ f (d*8) ∧
  f (d*9) ∧ f (d*12) ∧ f (d*16) ∧ ¬ f (d*18) ∧ ¬ f (d*24) ∧ ¬ f (d*36) ∧ f (d*54)

private theorem colouring (f : Nat → Prop)
    (h : ∀ d, d ∈ roots → Triangle f d) :
    Configuration f 1 ∨ Configuration f 2 ∨ Configuration f 3 := by
  have := h 1 (by decide)
  have := h 2 (by decide)
  have := h 3 (by decide)
  have := h 4 (by decide)
  have := h 6 (by decide)
  have := h 9 (by decide)
  have := h 8 (by decide)
  have := h 12 (by decide)
  have := h 18 (by decide)
  have := h 27 (by decide)
  have := h 16 (by decide)
  have := h 24 (by decide)
  have := h 36 (by decide)
  have := h 54 (by decide)
  unfold Triangle at *
  unfold Configuration
  grind only

private theorem indices : ∀ d ∈ roots, 0 < d ∧ d ≤ 54 ∧ d ∈ divisors ∧
    d*2 ∈ divisors ∧ d*3 ∈ divisors := by decide +kernel

private theorem triangle (g : Rules u v) (hc : PaperBound u v c) (hw : A+54*(c+1000) ≤ B)
    (h : ∀ i, i ∈ divisors → DenseAt u v q A B i ∨ DryAt u v q A B i)
    (hd : d ∈ roots) : Triangle (DenseAt u v q A B) d := by
  obtain ⟨pos,le,r,s,t⟩ := indices d hd
  have w₁ : A+d*1000 ≤ B := Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul le (Nat.le_trans (by decide : 1000 ≤ 1000) (Nat.le_add_left _ c))) A) hw
  have w₂ : A+d*(c+40) ≤ B := Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul le (Nat.add_le_add_left (by decide : 40 ≤ 1000) c)) A) hw
  have third := fun z : DenseAt u v q A B d => g.third z pos w₁
  refine ⟨?_,?_,third,not_both_dense_at g.star hc pos w₂⟩
  · rcases h _ r with y|a
    · exact .inl y
    rcases h _ s with y|b
    · exact .inr (.inl y)
    rcases h _ t with y|c
    · exact .inr (.inr y)
    exact False.elim (not_all_dry_at g.star hc pos w₂ a b c)
  · intro z y
    exact g.half z pos w₁ y ((h _ t).resolve_left (third z))

private theorem no_configuration (g : Rules u v) (h : ∀ i, i ∈ divisors → DenseAt u v q A B i ∨ DryAt u v q A B i)
    (hd : d = 1 ∨ d = 2 ∨ d = 3) (hw : A+51840 ≤ B)
    (e : Configuration (DenseAt u v q A B) d) : False := by
  obtain ⟨g1,d2,g3,g4,g6,g8,d9,d12,d16,g18,g24,g36,d54⟩ := e
  have dry (i : Nat) (hi : i ∈ [1,3,4,6,8,18,24,36]) (no : ¬ DenseAt u v q A B (d*i)) :
      DryAt u v q A B (d*i) := by
    have ds : ∀ d ∈ [1,2,3], ∀ i ∈ [1,3,4,6,8,18,24,36], d*i ∈ divisors := by
      decide +kernel
    exact (h _ (ds d (by simpa using hd) i hi)).resolve_left no
  exact g.forbidden (by omega : 0 < d) (by omega : A+d*17280 ≤ B)
    (dry _ (by decide) g1) d2 (dry _ (by decide) g3) (dry _ (by decide) g4)
    (dry _ (by decide) g6) (dry _ (by decide) g8) d9 d12 d16 (dry _ (by decide) g18)
    (dry _ (by decide) g24) (dry _ (by decide) g36) d54

/-- In one of the twenty rows there is a zero and, somewhere in that
row, two consecutive nonzeros. They need not occur in this order. -/
theorem mixed_at (rules : Rules u v) (q : Nat) (hc : PaperBound u v c) (hw : A+54*(c+1000) ≤ B) :
    ∃ d, d ∈ divisors ∧ ¬ DenseAt u v q A B d ∧ ¬ DryAt u v q A B d := by
  apply Classical.byContradiction
  intro no
  have h (i : Nat) (hi : i ∈ divisors) : DenseAt u v q A B i ∨ DryAt u v q A B i := by
    by_cases t : DenseAt u v q A B i
    · exact .inl t
    exact .inr (Classical.byContradiction fun g => no ⟨i,hi,t,g⟩)
  have big : A+51840 ≤ B := Nat.le_trans (Nat.add_le_add_left
    (Nat.le_trans (by decide : 51840 ≤ 54*1000)
      (Nat.mul_le_mul_left 54 (Nat.le_add_left 1000 c))) A) hw
  rcases colouring _ (fun _ hd => triangle rules hc hw h hd) with g|g|g
  · exact no_configuration rules h (hw := big) (d := 1) (by decide) g
  · exact no_configuration rules h (hw := big) (d := 2) (by decide) g
  · exact no_configuration rules h (hw := big) (d := 3) (by decide) g

end IMark.Long.FirstGrid
