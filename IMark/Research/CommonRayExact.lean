import IMark.Research.CommonRayOverlap

/-!
# Exact common-win counts on aligned factor-three intervals

Three statistics in the second game and the seed count of the first
game give one coefficient. Each additional factor of three increases
the excess over one fifth by exactly that coefficient.
-/

namespace IMark.Long.CommonRay

open CommonThin Rank.Phase14 Density

variable {a b n k q r : Nat}

noncomputable def ends (b : Nat) := RayCounts.triples RayCounts.terminal b

noncomputable def coefficient (a b : Nat) :=
  3*Tail.seeds a + 4*eventCount b + ends b + 6*pairCount b

theorem Rules.exact (h : Rules a b) (l : cut a b ≤ n) :
    wins (120*n-6) (240*n) = 48*n + coefficient a b := by
  have e := h.sum (n := 24*n-1) (by unfold cut at *; omega) (48*n)
  have ht : a ≤ n ∧ 4*b ≤ n ∧ 1 ≤ n := by unfold cut at l; omega
  rw [show 5*(24*n-1)-1=120*n-6 by omega,show 5*(48*n)=240*n by omega,
    show 24*n-1+1=24*n by omega,show 48*n=2*(24*n) by omega,
    h.first.seed_count (by omega)] at e
  have both := extras h.second ht.2.1
  rw [show 2*(24*n)=48*n by omega] at e
  have one := first_count h.first ht.1
  have two := RayCounts.exact_count h.second ht.2.1
  unfold coefficient ends eventCount pairCount RayCounts.loss at *
  omega

theorem Rules.nested (h : Rules a b) (l : cut a b ≤ n) (k : Nat) :
    wins (120*n-6) (120*(n*3^k-n)) =
      24*(n*3^k-n)+k*coefficient a b := by
  have pos : 0 < n := by unfold cut at l; omega
  induction k with
  | zero => simp [wins,total]
  | succ k ih =>
    have le := Nat.le_mul_of_pos_right n (Nat.pow_pos (n := k) (by decide : 0 < 3))
    have step := h.exact (n := n*3^k) (by omega)
    unfold wins at ih step ⊢
    rw [Nat.pow_succ,← Nat.mul_assoc,
      show 120*(n*3^k*3-n)=120*(n*3^k-n)+240*(n*3^k) by omega,total_add,
      show 120*n-6+120*(n*3^k-n)=120*(n*3^k)-6 by omega,ih,step,Nat.succ_mul k (coefficient a b)]
    omega

def Exact (q : Nat) :=
  ∃ N, ∀ n, N ≤ n → wins (120*n-6) (240*n)=48*n+q

theorem Rules.has_exact (h : Rules a b) : Exact (coefficient a b) :=
  ⟨cut a b,fun _ => h.exact⟩

theorem Exact.unique (p : Exact q) (s : Exact r) : q=r := by
  obtain ⟨N,l⟩ := p
  obtain ⟨M,h⟩ := s
  have := l (N+M) (by omega)
  have := h (N+M) (by omega)
  omega

theorem failure_iff_exact :
    (¬ Rank.Pointwise 1 4 ∧ ¬ Rank.Pointwise 2 3) ↔ ∃ q, Exact q := by
  constructor
  · intro h
    obtain ⟨_,_,p⟩ := rules_iff.mp h
    exact ⟨_,p.has_exact⟩
  · rintro ⟨q,N,h⟩
    have g1 : Rank.Star 1 4 := .inl ⟨rfl,rfl⟩
    have g2 : Rank.Star 2 3 := .inr ⟨rfl,rfl⟩
    rw [Stars.failure_iff_near g1,Stars.failure_iff_near g2]
    constructor
    · refine ⟨_,_,PhaseDensity.near_of_aligned (B := N) (C := 5*q+7)
        120 6 (by decide) (by decide) ?_⟩
      intro n l
      rw [show 2*(120*n)=240*n by omega]
      have := h n l
      have := joint_lower (120*n-6) (240*n)
      have := count_le g2 (120*n-6) (240*n)
      omega
    · refine ⟨_,_,PhaseDensity.near_of_aligned (B := N) (C := 5*q+7)
        120 6 (by decide) (by decide) ?_⟩
      intro n l
      rw [show 2*(120*n)=240*n by omega]
      have := h n l
      have := joint_lower (120*n-6) (240*n)
      have := count_le g1 (120*n-6) (240*n)
      omega

end IMark.Long.CommonRay
