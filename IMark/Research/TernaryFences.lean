import IMark.Research.TernaryStrip

/-!
# Empty subintervals at a common scale

A fence is an empty block just after a fixed ternary coordinate on
every scale. The space between two consecutive fences has exactly one
possible multiple of the scale. We keep a margin of 100 on both sides.
-/

namespace IMark.Ternary

variable {P : Nat → Prop} {a b l h i T x y z : Nat}

structure Fence (P : Nat → Prop) (i T x : Nat) : Prop where
  lo : i*3^T+100 < x
  hi : x+100 < (i+1)*3^T
  empty : ∀ t m, x*3^t ≤ m → m ≤ x*3^t+4 → ¬ P m

theorem Fence.lower (f : Fence P i T x) (t : Nat) :
    i*3^(T+t)+100 < x*3^t := by
  have p := Nat.pow_pos (n := t) (by decide : 0 < 3)
  have e := Nat.mul_lt_mul_of_pos_right f.lo p
  rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add] at e
  omega

theorem Fence.upper (f : Fence P i T x) (t : Nat) :
    x*3^t+100 < (i+1)*3^(T+t) := by
  have p := Nat.pow_pos (n := t) (by decide : 0 < 3)
  have e := Nat.mul_lt_mul_of_pos_right f.hi p
  rw [Nat.add_mul, Nat.mul_assoc (i+1), ← Nat.pow_add] at e
  omega

theorem ND.fences (nd : ND P) (b : Nat) :
    ∃ N, ∀ T, N ≤ T → ∀ i, 0 < i → i ≤ b → ∃ x, Fence P i T x := by
  induction b with
  | zero => exact ⟨0,fun _ _ _ lo hi => by omega⟩
  | succ b ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨r,l,h,hl,lh,hh,N,g⟩ := nd (b+1) (b+2) (by omega) (by omega)
    refine ⟨M+r+N+5,?_⟩
    intro T hT i hi ib
    by_cases low : i ≤ b
    · exact hM _ (by omega) i hi low
    rw [show i = b+1 by omega]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ T by omega)
    have big : 243 ≤ 3^s :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ s by omega)
    have left := Nat.mul_le_mul_right (3^s) hl
    have right := Nat.mul_le_mul_right (3^s) hh
    have middle := Nat.mul_le_mul_right (3^s) lh
    rw [Nat.succ_mul, Nat.mul_assoc, ← Nat.pow_add] at left
    rw [Nat.succ_mul, Nat.mul_assoc (b+2), ← Nat.pow_add] at right
    rw [Nat.succ_mul] at middle
    refine ⟨l*3^s, by omega, ?_, ?_⟩
    · change l*3^s+100 < (b+2)*3^(r+s)
      omega
    intro t m lo up
    have size := Nat.mul_le_mul_right (3^t) middle
    rw [Nat.add_mul] at size
    have positive := Nat.le_mul_of_pos_right (3^s)
      (Nat.pow_pos (n := t) (by decide : 0 < 3))
    apply g (s+t) (by omega) m
    · rw [Nat.pow_add, ← Nat.mul_assoc]
      omega
    · rw [Nat.pow_add, ← Nat.mul_assoc]
      omega

private theorem glued (f : Gap P 1 x y) (g : Gap P 1 y z) : Gap P 1 x z := by
  obtain ⟨M,hM⟩ := f
  obtain ⟨N,hN⟩ := g
  refine ⟨M+N,?_⟩
  intro k hk m lo hi p
  by_cases h : 1*m ≤ y*3^k
  · exact hM k (by omega) m lo h p
  exact hN k (by omega) m (by omega) hi p

/-- The only task on each interval is to rule out a hit between its
cuts at every scale. The application supplies that implication. -/
theorem ND.gap_of_pairs (nd : ND P) (ha : 0 < a) (al : a < l)
    (lh : l < h) (hb : h < b)
    (pairs : ∀ i T x y, a ≤ i → i+2 ≤ b → Fence P i T x → Fence P (i+1) T y →
      Gap P 1 x y) : Gap P 1 l h := by
  obtain ⟨T,hT⟩ := nd.fences b
  have cuts := hT T (Nat.le_refl _)
  have join (j : Nat) (jl : a < j) (jr : j < b)
      {y : Nat} (f : Fence P j T y) : ∃ x, Fence P a T x ∧ Gap P 1 x y := by
    induction j generalizing y with
    | zero => omega
    | succ j ih =>
      obtain ⟨z,hz⟩ := cuts j (by omega) (by omega)
      have step := pairs j T z y (by omega) (by omega) hz f
      by_cases e : j = a
      · subst j
        exact ⟨_,hz,step⟩
      obtain ⟨x,hx,g⟩ := ih (by omega) (by omega) hz
      exact ⟨_,hx,glued g step⟩
  obtain ⟨y,hy⟩ := cuts h (by omega) (by omega)
  obtain ⟨x,hx,N,g⟩ := join h (by omega) hb hy
  apply Gap.unshift T
  refine ⟨N,?_⟩
  intro k hk m lo hi
  have ex := hx.hi
  have ey := hy.lo
  have lower := Nat.mul_le_mul_right (3^T) (show a+1 ≤ l by omega)
  exact g k hk m
    (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) lo)
    (Nat.le_trans hi (Nat.mul_le_mul_right _ (by omega)))

/-- If a hit can only stop at a triple of another hit, absence on
any one scale suffices. -/
theorem Fence.recurs (f : Fence P (i+1) T y) (notGap : ¬ Gap P 1 x y)
    (stop : ∀ t m, x*3^(t+1) ≤ m → m+1 ≤ y*3^(t+1) →
       P m → ¬ P (m+1) → P ((m+1)/3)) :
    ∀ t, ∃ m, x*3^t ≤ m ∧ m ≤ y*3^t ∧ P m := by
  intro t
  apply Classical.byContradiction
  intro first
  apply notGap
  refine ⟨t,?_⟩
  have empty (k : Nat) (hk : t ≤ k) (n : Nat)
      (lo : x*3^k ≤ n) (hi : n ≤ y*3^k) : ¬ P n := by
    induction k generalizing n with
    | zero =>
      intro hn
      apply first
      rw [show t = 0 by omega]
      exact ⟨n,lo,hi,hn⟩
    | succ k ih =>
      intro hn
      by_cases e : t = k+1
      · apply first
        rw [e]
        exact ⟨n,lo,hi,hn⟩
      have behind := ih (by omega)
      have persist (m : Nat) (low : n ≤ m) (high : m ≤ y*3^(k+1)) : P m := by
        induction m with
        | zero => rwa [show n = 0 by omega] at hn
        | succ m ind =>
          by_cases eq : n = m+1
          · rwa [eq] at hn
          apply Classical.byContradiction
          intro last
          have p := stop k m (by omega) high (ind (by omega) (by omega)) last
          rw [Nat.pow_succ, ← Nat.mul_assoc] at lo high
          exact behind ((m+1)/3) (by omega) (by omega) p
      exact f.empty (k+1) _ (Nat.le_refl _) (by omega) (persist _ hi (Nat.le_refl _))
  intro k hk n lo hi
  rw [Nat.one_mul] at lo hi
  exact empty k hk n lo hi

end IMark.Ternary
