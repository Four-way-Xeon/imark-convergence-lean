import IMark.Research.SparseWavesCode

/-!
# Permanent disagreement over a prescribed division sequence

Fix f as the common source of the division values for two guesses.
At f = value u v this is exactly the legal-guess definition in the
paper. Here we also consider the finitely edited hosts constructed in
SparseWaves. A missing class for the host permits a legal seed enforcing
zeros on every subsequent multiple, from every sufficiently late start.
No such missing class has been established for either genuine game.
-/

namespace IMark.Long.SparseWaves.Host

variable {u v a m n N M k b e : Nat} {f g d : Nat → Nat}

/-- The guesses use the same f for both exact division moves. -/
def LegalOver (u v a : Nat) (f g : Nat → Nat) : Prop :=
  (∀ n, a+v ≤ n → g n = mex (g (n-v) :: g (n-u) :: (divisions [2,3] n).map f)) ∧
  ∀ n, a ≤ n → n < a+v → g n ≤ (moves u v n).length

theorem genuine : LegalOver u v a (value u v) g ↔ Legal u v a g := Iff.rfl

/-- From every sufficiently late origin the host and another guess
are both legal and disagree at every following multiple of u+v. -/
def Permanent (u v : Nat) (f : Nat → Nat) : Prop :=
  ∃ A, ∀ a, A ≤ a → LegalOver u v a f f ∧ ∃ g, LegalOver u v a f g ∧
    ∀ n, a ≤ n → (u+v) ∣ n → f n ≠ 0 ∧ g n = 0

private theorem self_legal (hu : 0 < u) (hv : u < v) (host : SelfTail u v N f) (ha : N ≤ a) :
    LegalOver u v a f f := by
  constructor
  · intro n hn
    rw [host n (by omega)]
    simp [moves,IMark.moves,hu,show u ≤ n by omega,show 0 < v by omega,show v ≤ n by omega]
  · intro n hn _
    have sub : List.range (f n) ⊆ (moves u v n).map f := by
      intro i hi
      apply mem_of_lt_mex
      have := List.mem_range.mp hi
      rwa [host n (by omega)] at this
    simpa using List.nodup_range.length_le_of_subset sub

/-- Prescribe zero on multiples and one elsewhere in the seed. -/
private def alternative (u v a : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a+v ≤ n then
    mex (alternative u v a f (n-v) :: alternative u v a f (n-u) :: (divisions [2,3] n).map f)
  else if (u+v) ∣ n then 0 else 1
termination_by n

private theorem valid (hu : 0 < u) (hv : u < v) (ha : v ≤ a) :
    LegalOver u v a f (alternative u v a f) := by
  constructor
  · intro n hn
    rw [alternative,ite_eq_left ⟨hu,hv,hn⟩]
  · intro n hn lt
    rw [alternative,ite_eq_right (by omega)]
    simp only [moves,ite_eq_left (show 0 < v ∧ v ≤ n by omega),List.length_cons]
    split <;> omega

private theorem keep (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (clear : ∀ n, a ≤ n → (u+v) ∣ n → 0 ∉ (divisions [2,3] n).map f)
    (n : Nat) (lo : a ≤ n) (dn : (u+v) ∣ n) : alternative u v a f n = 0 := by
  have law := (valid (f := f) hu hv ha).1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : n < a+v
    · rw [alternative,ite_eq_right (by omega),ite_eq_left dn]
    have avoid (x y : Nat) (step : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
        alternative u v a f (n-x) ≠ 0 := by
      by_cases early : n-x < a+v
      · have off : ¬ (u+v) ∣ n-x := by
          intro d
          have dx := Nat.dvd_sub dn d
          rw [show n-(n-x) = x by omega] at dx
          have := Nat.le_of_dvd (by omega : 0 < x) dx
          omega
        rw [alternative,ite_eq_right (by omega),ite_eq_right off]
        omega
      have dy : (u+v) ∣ n-x-y := by
        rw [show n-x-y = n-(u+v) by omega]
        exact Nat.dvd_sub dn (Nat.dvd_refl _)
      have eq := ih (n-x-y) (by omega) (by omega) dy
      rw [law _ (by omega)]
      intro z
      apply (mex_eq_zero_iff _).mp z
      rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [eq]
    rw [law _ (by omega),mex_eq_zero_iff]
    simp only [List.mem_cons,not_or]
    exact ⟨Ne.symm (avoid v u (.inr ⟨rfl,rfl⟩)),Ne.symm (avoid u v (.inl ⟨rfl,rfl⟩)),
      clear _ lo dn⟩

theorem missing (hu : 0 < u) (hv : u < v)
    (h₂ : Nat.Coprime (u+v) 2) (h₃ : Nat.Coprime (u+v) 3)
    (host : SelfTail u v N f) (none : ∀ n, M ≤ n → (u+v) ∣ n → f n ≠ 0) :
    Permanent u v f := by
  refine ⟨max N (max v (3*M)),?_⟩
  intro a ha
  have high : v ≤ a := by omega
  refine ⟨self_legal hu hv host (by omega),alternative u v a f,valid hu hv high,?_⟩
  have clear (x : Nat) (lo : a ≤ x) (d : (u+v) ∣ x) :
      0 ∉ (divisions [2,3] x).map f := by
    intro z
    obtain ⟨y,e,p⟩ := List.mem_map.mp z
    obtain ⟨q,hq,_,_,div,rfl⟩ := mem_divisions.mp e
    have whole : (u+v) ∣ q * (x/q) := by rwa [Nat.mul_div_cancel' div]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact none _ (by omega) (h₂.dvd_of_dvd_mul_left whole) p
    · exact none _ (by omega) (h₃.dvd_of_dvd_mul_left whole) p
  exact fun x lo d => ⟨none x (by omega) d,keep hu hv high clear _ lo d⟩

/-- For any such host, this particular strong form of disagreement is
equivalent to the eventual absence of zeros on the stated progression. -/
theorem permanent_iff (hu : 0 < u) (hv : u < v)
    (h₂ : Nat.Coprime (u+v) 2) (h₃ : Nat.Coprime (u+v) 3)
    (host : SelfTail u v N f) :
    Permanent u v f ↔ ∃ M, ∀ n, M ≤ n → (u+v) ∣ n → f n ≠ 0 := by
  constructor
  · rintro ⟨A,h⟩
    obtain ⟨_,_,t⟩ := (h A (Nat.le_refl _)).2
    exact ⟨A,fun n hn d => (t n hn d).1⟩
  rintro ⟨_,h⟩
  exact missing hu hv h₂ h₃ host h

theorem actual_iff (hu : 0 < u) (hv : u < v)
    (h₂ : Nat.Coprime (u+v) 2) (h₃ : Nat.Coprime (u+v) 3) :
    Permanent u v (value u v) ↔ ∃ M, ∀ n, M ≤ n → (u+v) ∣ n → value u v n ≠ 0 :=
  permanent_iff hu hv h₂ h₃ (N := 0) (fun n _ => value_eq _ _ n)

theorem actual_no_bound (hu : 0 < u) (hv : u < v) (p : Permanent u v (value u v)) :
    ¬ ∃ c, PaperBound u v c := by
  obtain ⟨A,h⟩ := p
  rintro ⟨c,bound⟩
  obtain ⟨hf,g,hg,q⟩ := h A (Nat.le_refl _)
  have large : A+c ≤ (A+c)*(u+v) := Nat.le_mul_of_pos_right _ (by omega)
  have ⟨nz,z⟩ := q ((A+c)*(u+v)) (by omega) (Nat.dvd_mul_left _ _)
  exact nz ((bound.tail hu hv hf hg large).trans z)

theorem edited (hu : 0 < u) (hv : u < v) (sum : u+v = 5)
    (p : Edited u v a k f) : Permanent u v f := by
  apply missing (M := a) hu hv (by rw [sum]; decide) (by rw [sum]; decide) p.resume
  rw [sum]
  exact p.no_five

theorem coded {s : Nat → Prop} (hu : 0 < u) (hv : u < v) (sum : u+v = 5)
    (p : Code.Encodes u v a b e d s f) (done : ∀ i, k ≤ i → ¬ s i)
    (mono : ∀ i j, i ≤ j → d i ≤ d j) : Permanent u v f := by
  apply missing (M := a) hu hv (by rw [sum]; decide) (by rw [sum]; decide) (p.tail done mono)
  intro n hn hd
  rw [sum] at hd
  exact p.avoid n hn (Nat.mod_eq_zero_of_dvd hd)

end IMark.Long.SparseWaves.Host
