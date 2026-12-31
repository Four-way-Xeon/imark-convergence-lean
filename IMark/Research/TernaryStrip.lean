import IMark.Research.TernaryDefs

/-!
# An aligned first occurrence cannot be cancelled on the same scale

Between two empty blocks bracketed around r * 3^t, the first hit
must be at r * 3^t. A hit on the next scale prevents that hit, by
the triple exclusion. But to go from a hit to the right empty block
on the next scale would require a hit on the smaller scale.
-/

namespace IMark.Ternary

variable {P : Nat → Prop} {a b i t x y m : Nat}

structure Strip (P : Nat → Prop) (a b : Nat) : Prop where
  first : ∀ t m, a*3^t ≤ m → m ≤ b*3^t →
    (∀ j, 1 ≤ j → j ≤ 4 → ¬ P (m-j)) → P m → 3^t ∣ m
  stop : ∀ t m, a*3^t ≤ m → m+1 ≤ b*3^t → P m → ¬ P (m+1) →
    3 ∣ m+1 ∧ P ((m+1)/3)
  triple : ∀ m, 0 < m → P m → ¬ P (3*m)

/-- Four empty positions in the open interval (i,i+1), at scale t. -/
structure Cut (P : Nat → Prop) (i t x : Nat) : Prop where
  lo : i*3^t < x
  hi : x+4 < (i+1)*3^t
  empty : ∀ n, x ≤ n → n ≤ x+4 → ¬ P n

theorem ND.cut (nd : ND P) (hi : 0 < i) :
    ∃ T, ∀ t, T ≤ t → ∃ x, Cut P i t x ∧ Cut P i (t+1) (3*x) := by
  obtain ⟨r,l,h,hl,lh,hh,N,hN⟩ := nd i (i+1) hi (by omega)
  have make (s : Nat) (hs : N+2 ≤ s) : Cut P i (r+s) (l*3^s) := by
    have big : 9 ≤ 3^s := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ s by omega)
    have left := Nat.mul_lt_mul_of_pos_right hl (show 0 < 3^s by omega)
    have right := Nat.mul_lt_mul_of_pos_right hh (show 0 < 3^s by omega)
    have size := Nat.mul_le_mul_right (3^s) lh
    rw [Nat.succ_mul] at size
    rw [Nat.mul_assoc, ← Nat.pow_add] at left
    rw [Nat.mul_assoc _ (3^r), ← Nat.pow_add] at right
    refine ⟨left, by omega, ?_⟩
    intro n lo hi'
    apply hN s (by omega) n <;> omega
  refine ⟨r+(N+2),?_⟩
  intro t ht
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ t by omega)
  exact ⟨_,make s (by omega),by
    have := make (s+1) (by omega)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3, ← Nat.add_assoc] at this
    exact this⟩

theorem ND.cuts (nd : ND P) (b : Nat) :
    ∃ T, ∀ t, T ≤ t → ∀ i, 0 < i → i ≤ b →
      ∃ x, Cut P i t x ∧ Cut P i (t+1) (3*x) := by
  induction b with
  | zero => exact ⟨0,fun _ _ i hi hi' => by omega⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := nd.cut (i := b+1) (by omega)
    refine ⟨max N M,?_⟩
    intro t ht i hi hi'
    by_cases e : i ≤ b
    · exact hN t (by omega) i hi e
    · rw [show i = b+1 by omega]
      exact hM t (by omega)

/-- Between the two cuts, every first hit has the same place. -/
theorem Strip.anchor (h : Strip P a b) (hi : a ≤ i) (hb : i+2 ≤ b)
    (hx : Cut P i t x) (hy : Cut P (i+1) t y)
    (hl : x ≤ m) (hr : m ≤ y) (p : P m) : P ((i+1)*3^t) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have lower := hx.lo
    have upper : y+4 < (i+2)*3^t := hy.hi
    have v : x+4 < m := Nat.lt_of_not_ge fun e => hx.empty m hl e p
    by_cases old : ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ P (m-j)
    · obtain ⟨j,one,four,pj⟩ := old
      exact ih (m-j) (by omega) (by omega) (by omega) pj
    have notOld : ∀ j, 1 ≤ j → j ≤ 4 → ¬ P (m-j) :=
      fun j j1 j4 pj => old ⟨j,j1,j4,pj⟩
    have lo := Nat.mul_le_mul_right (3^t) hi
    have up := Nat.mul_le_mul_right (3^t) hb
    obtain ⟨q,eq⟩ := h.first t m (by omega) (by omega) notOld p
    rw [Nat.mul_comm] at eq
    have ql : i < q := Nat.lt_of_mul_lt_mul_right (by rw [← eq]; omega)
    have qr : q < i+2 := Nat.lt_of_mul_lt_mul_right (by rw [← eq]; omega)
    rwa [eq, show q = i+1 by omega] at p

theorem Strip.separate (h : Strip P a b) (hi : a ≤ i) (hb : i+2 ≤ b)
    (hx : Cut P i t x) (hx' : Cut P i (t+1) (3*x))
    (hy : Cut P (i+1) t y) (hy' : Cut P (i+1) (t+1) (3*y))
    (hl : 3*x ≤ m) (hr : m ≤ 3*y) : ¬ P m := by
  intro p
  have hp := h.anchor hi hb hx' hy' hl hr p
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3] at hp
  have no := h.triple ((i+1)*3^t) (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
  have low := Nat.mul_le_mul_right (3^(t+1)) hi
  have high := Nat.mul_le_mul_right (3^(t+1)) hb
  have left := hx'.lo
  have right : 3*y+4 < (i+2)*3^(t+1) := hy'.hi
  have persistent (n : Nat) (hn : m ≤ n) (hy₀ : n ≤ 3*y) : P n := by
    induction n with
    | zero => rwa [show m = 0 by omega] at p
    | succ n ih =>
      by_cases eq : m = n+1
      · rwa [eq] at p
      apply Classical.byContradiction
      intro endHit
      obtain ⟨_,pq⟩ := h.stop (t+1) n (by omega) (by omega) (ih (by omega) (by omega)) endHit
      exact no (h.anchor hi hb hx hy (m := (n+1)/3) (by omega) (by omega) pq) hp
  exact hy'.empty (3*y) (by omega) (by omega) (persistent (3*y) hr (by omega))

/-- Consecutive cuts cover every closed subinterval with integer
endpoints strictly inside the strip. -/
theorem Strip.gap (h : Strip P a b) (nd : ND P) (ha : 0 < a)
    {l r : Nat} (hl : a < l) (_ : l < r) (hr : r < b) : Gap P 1 l r := by
  obtain ⟨T,find⟩ := nd.cuts b
  refine ⟨T+1,?_⟩
  intro k hk n hn hn'
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.one_mul] at hn hn'
    have claim (j : Nat) (jl : a ≤ j) (jr : j < b)
        (right : ∃ y, Cut P j k y ∧ Cut P j (k+1) (3*y) ∧ n ≤ 3*y) : ¬ P n := by
      induction j with
      | zero => omega
      | succ j ih =>
        obtain ⟨y,hy,hy',ny⟩ := right
        have ja : a ≤ j := by
          have := hy'.hi
          by_cases e : j+1 = a
          · have hb := Nat.mul_le_mul_right (3^(k+1)) (show j+1+1 ≤ l by omega)
            omega
          omega
        obtain ⟨x,hx,hx'⟩ := find k (by omega) j (by omega) (by omega)
        by_cases lo : 3*x ≤ n
        · exact h.separate ja (by omega) hx hx' hy hy' lo ny
        exact ih ja (by omega) ⟨x,hx,hx',by omega⟩
    obtain ⟨y,hy,hy'⟩ := find k (by omega) r (by omega) (by omega)
    exact claim r (by omega) hr ⟨y,hy,hy',Nat.le_trans hn' (Nat.le_of_lt hy'.lo)⟩

theorem Gap.unshift {l h : Nat} (N : Nat) (g : Gap P 1 (l*3^N) (h*3^N)) :
    Gap P 1 l h := by
  obtain ⟨T,g⟩ := g
  refine ⟨N+T,?_⟩
  intro k hk m hl hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ k by omega)
  apply g j (by omega) m
  · rwa [Nat.mul_assoc, ← Nat.pow_add]
  · rwa [Nat.mul_assoc, ← Nat.pow_add]

end IMark.Ternary
