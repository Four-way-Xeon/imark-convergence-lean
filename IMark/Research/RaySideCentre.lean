import IMark.Research.RaySideFirst

/-!
# The centre-one bit, its sixfold stabilization, and exclusion of fours

After the exceptional tail law starts, neither subtraction follower of
a late centre has value one. Thus the question whether the centre has
value one satisfies a pure division recurrence. Two iterations along
the diagonal give the same answer as one.
-/

namespace IMark.Long.Rank.Phase14.Tail

variable {n m b : Nat}

def One (n : Nat) := value 1 4 (5*n)=1

theorem Law.never_left_one (h : Law b) (size : 400*b ≤ n) :
    value 1 4 (5*n-1) ≠ 1 := by
  have := h.pos
  by_cases yes : event n
  · have odd := h.odd _ (by omega) yes
    exact avoid_one (by omega) (h.two (n := (n-1)/2) (by omega)) (.inr (.inr (by omega)))
  exact h.left_not_one (by omega) yes

private theorem child_ne (size : 4 ≤ n) {d : Nat} (prime : d=2 ∨ d=3) (dv : d ∣ n)
    (atOne : value 1 4 n=1) : value 1 4 (n/d) ≠ 1 := by
  intro other
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega)] at atOne
  apply mex_not_mem _
  rw [atOne.trans other.symm,List.mem_cons,List.mem_cons]
  right;right
  exact List.mem_map.mpr ⟨n/d,mem_divisions.mpr
    ⟨d,by simp [prime],by omega,by omega,dv,rfl⟩,rfl⟩

theorem Law.center_one (h : Law b) (size : 400*b ≤ n) :
    One n ↔ (2 ∣ n → ¬One (n/2)) ∧ (3 ∣ n → ¬One (n/3)) := by
  have := h.pos
  constructor
  · intro atOne
    unfold One at *
    constructor
    · intro dv
      rw [show 5*(n/2)=5*n/2 by omega]
      exact child_ne (by omega) (.inl rfl) (by omega) atOne
    intro dv
    rw [show 5*(n/3)=5*n/3 by omega]
    exact child_ne (by omega) (.inr rfl) (by omega) atOne
  rintro ⟨l,r⟩
  apply forced_one (by omega) (h.center _ (by omega)) (h.never_left_one size)
  · rw [show 5*n-4=5*(n-1)+1 by omega]
    exact h.right_not_one (by omega)
  · intro dv
    rw [show 5*n/2=5*(n/2) by omega]
    exact l (by omega)
  intro dv
  rw [show 5*n/3=5*(n/3) by omega]
  exact r (by omega)

theorem Law.six (h : Law b) (size : 400*b ≤ 6*n) :
    One (6*n) ↔ ¬One (3*n) ∧ ¬One (2*n) := by
  rw [h.center_one size,show 6*n/2=3*n by omega,show 6*n/3=2*n by omega]
  simp [show 2 ∣ 6*n by omega,show 3 ∣ 6*n by omega]

theorem Law.rise (h : Law b) (size : 400*b ≤ 2*n) (yes : One n) : One (6*n) := by
  apply (h.six (by omega)).mpr
  constructor
  · intro q
    have := ((h.center_one (n := 3*n) (by omega)).mp q).2 (by omega)
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at this
    contradiction
  intro q
  have := ((h.center_one size).mp q).1 (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at this
  contradiction

/-- Diagonals stabilize after one multiplication by six. -/
theorem Law.stable (h : Law b) (size : 400*b ≤ 4*n) :
    One (36*n) ↔ One (6*n) := by
  rw [show 36*n=6*(6*n) by omega]
  refine ⟨?_,h.rise (by omega)⟩
  intro atTop
  obtain ⟨l,r⟩ := (h.six (by omega)).mp atTop
  apply (h.six (by omega)).mpr
  constructor
  · intro hit
    exact l (by rw [show 3*(6*n)=6*(3*n) by omega];exact h.rise (by omega) hit)
  intro hit
  exact r (by rw [show 2*(6*n)=6*(2*n) by omega];exact h.rise (by omega) hit)

theorem Law.both (h : Law b) (size : 400*b ≤ n) (odd : ¬2 ∣ n) (no : ¬ One n) :
    One (3*n) ∧ One (2*n) := by
  have yes : 3 ∣ n ∧ One (n/3) := by
    apply Classical.byContradiction
    intro bad
    exact no ((h.center_one size).mpr ⟨fun dv => False.elim (odd dv),fun dv hit => bad ⟨dv,hit⟩⟩)
  constructor
  · apply (h.center_one (n := 3*n) (by omega)).mpr
    exact ⟨fun dv => by omega,fun _ => by rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]⟩
  apply (h.center_one (n := 2*n) (by omega)).mpr
  refine ⟨fun _ => by rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)],?_⟩
  intro _
  have := yes.1
  have eq : 2*n/3=2*(n/3) := by omega
  rw [eq]
  intro hit
  have positive := h.pos
  have nz := child_ne (n := 5*(2*(n/3))) (by omega) (.inl rfl) (by omega) hit
  rw [show 5*(2*(n/3))/2=5*(n/3) by omega] at nz
  exact nz yes.2

theorem six_rule (size : 4 ≤ n) (dv : 6 ∣ n) :
    value 1 4 n=mex [value 1 4 (n-4),value 1 4 (n-1),value 1 4 (n/2),value 1 4 (n/3)] := by
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega)]
  simp [divValues,divisions,show 0 < n by omega,show 2 ∣ n by omega,show 3 ∣ n by omega]

theorem duplicate {a d x y : Nat} (same : a=d ∨ x=y) : mex [a,d,x,y] ≠ 4 := by
  intro high
  have mem (k : Nat) (lt : k < 4) := mem_of_lt_mex (Nat.lt_of_lt_of_eq lt high.symm)
  have i := mem 0 (by decide)
  have j := mem 1 (by decide)
  have l := mem 2 (by decide)
  have r := mem 3 (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i j l r
  grind

theorem Law.no_center_four (h : Law b) (size : 400*b ≤ n) : value 1 4 (30*n) ≠ 4 := by
  have := h.pos
  by_cases yes : One n
  · have top := h.rise (by omega) yes
    unfold One at top
    rw [show 5*(6*n)=30*n by omega] at top
    omega
  rw [six_rule (by omega) (by omega)]
  apply duplicate
  by_cases odd : ¬2 ∣ n
  · right
    obtain ⟨a,d⟩ := h.both size odd yes
    unfold One at a d
    rw [show 30*n/2=5*(3*n) by omega,show 30*n/3=5*(2*n) by omega,a,d]
  have z : left (6*n) := (h.left_rule _ (by omega)).mpr
    ⟨fun e => h.odd _ (by omega) e (by omega),
      fun e => by have := ((h.triple _ (by omega)).mp e).1;omega⟩
  have u : right (6*n-1) := (h.right_rule _ (by omega)).mpr (by
    rintro ⟨_,e⟩
    exact h.odd _ (by omega) e (by omega))
  unfold left at z
  unfold right at u
  left
  rw [show 30*n-4=5*(6*n-1)+1 by omega,show 30*n-1=5*(6*n)-1 by omega,z,u]

end IMark.Long.Rank.Phase14.Tail
