import IMark.Research.EvenAligned

/-!
# The exact criterion for steps 2 and an even v

For v congruent to 2 modulo 24, two fixed classes of heaps reset
every prediction. In the odd lane the class 5 has predecessors that
can third to a loss. In the even lane the class 20 has predecessors
that can halve to a loss. A separate induction on the true game
shows that halving the class 20 itself always leads to a win.
Both subtractions decrease the residue by two.
-/

namespace IMark.Long.EvenAligned

open Tracks

variable {v n a d : Nat} {f g : Nat → Nat}

private theorem real_loss (left : 2 ≤ n → value 2 v (n-2) ≠ 0)
    (right : v ≤ n → value 2 v (n-v) ≠ 0) (free : 0 ∉ divValues 2 v n) :
    value 2 v n = 0 := by
  rw [value_eq,mex_eq_zero_iff]
  unfold divValues at free
  unfold moves IMark.moves
  split <;> split <;> simp only [List.map_cons,List.mem_cons] <;> grind

private theorem gate (pick : d = 2 ∨ d = 3) (pos : 0 < n) (dv : d ∣ n)
    (z : value 2 v (n/d) = 0) : 0 ∈ divValues 2 v n := by
  have mem : d ∈ [2,3] := by simpa using pick
  exact List.mem_map.mpr ⟨n/d,mem_divisions.mpr ⟨d,mem,by omega,pos,dv,rfl⟩,z⟩

/-- The odd lane has a fixed phase from the first heap. -/
theorem two_odd (row : v%24 = 2) (res : n%4 = 1) : value 2 v n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have win (m : Nat) (lt : m < n) (hm : m%4 = 3) : value 2 v m ≠ 0 := by
      have z := ih (m-2) (by omega) (by omega)
      simpa [Nat.sub_add_cancel (by omega : 2 ≤ m)] using add_u_ne (by decide) z
    apply real_loss
    · intro _; exact win _ (by omega) (by omega)
    · intro _; exact win _ (by omega) (by omega)
    intro g
    rcases gate_cases g with ⟨_,_⟩|⟨_,z⟩
    · omega
    exact win _ (by omega) (by omega) z

private theorem half_gate (row : v%24 = 2) (res : n%8 = 2) :
    0 ∈ divValues 2 v n :=
  gate (.inl rfl) (by omega) (by omega) (two_odd row (by omega))

/-- If n is 20 modulo 24, n/2 is either 2 modulo 8 or two above
a smaller heap in the same class 20. -/
theorem two_even (row : v%24 = 2) (res : n%24 = 20) : value 2 v n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have win (m : Nat) (hm : m%8 = 2) : value 2 v m ≠ 0 := by
      intro z
      have q := quotient_ne (.inl rfl) (show 0 < m/2 by omega)
        (show value 2 v (2*(m/2)) = 0 by rwa [show 2*(m/2)=m by omega])
      exact q (two_odd row (by omega))
    apply real_loss
    · intro _; exact win _ (by omega)
    · intro _; exact win _ (by omega)
    intro g
    rcases gate_cases g with ⟨_,z⟩|⟨_,_⟩
    · by_cases first : n/2%8 = 2
      · exact win _ first z
      have p := ih (n/2-2) (by omega) (by omega)
      exact add_u_ne (by decide) p (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ n/2)])
    omega

private theorem reset_two (lt : 2 < v) (row : v%24 = 2) (hf : Follows 2 v a f)
    (late : a+2*v ≤ n) (hit : n%24 = 5 ∨ n%24 = 20) : f n = 0 := by
  have stop (m : Nat) (hm : a+v ≤ m) (res : m%24 = 3 ∨ m%24 = 18) : f m ≠ 0 := by
    intro z
    apply ((zero_iff hf hm).mp z).2.2
    rcases res with r | r
    · exact gate (.inr rfl) (by omega) (by omega) (two_odd row (by omega))
    exact half_gate row (by omega)
  apply (zero_iff hf (by omega)).mpr
  refine ⟨stop _ (by omega) (by omega),stop _ (by omega) (by omega),?_⟩
  rcases hit with odd | even
  · intro e
    have := gate_dvd e
    omega
  exact ((zero_iff (real_follows (by decide : 0 < 2) lt a)
    (by omega)).mp (two_even row even)).2.2

/-- The bound also applies to unbounded initial values, provided the
two traces use the true division data after the initial window. -/
theorem two_agree (lt : 2 < v) (row : v%24 = 2) (hf : Follows 2 v a f) (hg : Follows 2 v a g)
    (late : a+13*v ≤ n) : f n = g n := by
  have agree (k m : Nat) (hm : a+2*v+k*v ≤ m)
      (target : m%24 = (5+2*k)%24 ∨ m%24 = (20+2*k)%24) : f m = g m := by
    induction k generalizing m with
    | zero =>
      have hit : m%24 = 5 ∨ m%24 = 20 := target
      exact (reset_two lt row hf (by omega) hit).trans (reset_two lt row hg (by omega) hit).symm
    | succ k ih =>
      rw [Nat.succ_mul k] at hm
      rw [hf _ (by omega),hg _ (by omega),ih (m-v) (by omega) (by omega),
        ih (m-2) (by omega) (by omega)]
  have hit : ∃ k, k ≤ 11 ∧ (n%24 = (5+2*k)%24 ∨ n%24 = (20+2*k)%24) := by
    by_cases even : 2 ∣ n
    · exact ⟨(n+4)%24/2,by omega,.inr (by omega)⟩
    exact ⟨(n+19)%24/2,by omega,.inl (by omega)⟩
  obtain ⟨k,small,target⟩ := hit
  have := Nat.mul_le_mul_right v small
  exact agree k n (by omega) target

theorem two_bound (lt : 2 < v) (row : v%24 = 2) : PaperBound 2 v (13*v) :=
  ⟨by omega,fun _ _ _ hf hg _ late _ => two_agree lt row hf.1 hg.1 late⟩

/-- Complete classification for an even second step. -/
theorem two_iff (lt : 2 < v) (even : 2 ∣ v) :
    (∃ c, PaperBound 2 v c) ↔ v%24 = 2 := by
  constructor
  · rintro ⟨_,bound⟩
    have e := (necessary (by decide) lt (by decide) even bound).2.2.2
    rw [Nat.gcd_eq_left_iff_dvd.mpr even] at e
    omega
  exact fun row => ⟨_,two_bound lt row⟩

end IMark.Long.EvenAligned
