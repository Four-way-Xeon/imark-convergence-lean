import IMark.Research.PulsePeriod

/-!
# Removing factors of two from a progression of losses

Write L(x) for a loss at x-3 in the subtraction 1,4 game. Three
successive ternary scales of L at 6n,18n,54n force L at 9n. On a
whole progression this replaces a factor two by a factor three.
An odd step divisible by three admits a second progression of
losses at offset +2.
-/

namespace IMark.Long.Pulse.Left

open Tracks

variable {n x y d b a : Nat}

def L (x : Nat) := Z 1 (x-3)
def Line (d : Nat) := ∀ m, 0 < m → L (d*m)

private theorem ordinary (big : 4 ≤ x) (two : ¬ 2 ∣ x) (three : ¬ 3 ∣ x)
    (u : ¬ Z 1 (x-1)) (v : ¬ Z 1 (x-4)) : Z 1 x := by
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) big).mpr
  exact ⟨v,u,fun g => (gate_cases g).elim (fun e => two e.1) (fun e => three e.1)⟩

private theorem right (big : 3 ≤ x) (h : L x) : ¬ Z 1 (x-2) := by
  rw [show x-2 = x-3+1 by omega]
  exact add_u_ne (by decide) h

theorem pair (big : 6 ≤ x) (six : 6 ∣ x) (h : L x) (triple : L (3*x)) :
    Z 1 (x-5) := by
  have miss : ¬ Z 1 (x-1) := quotient_ne (Or.inr rfl) (by omega)
    (by rw [show 3*(x-1) = 3*x-3 by omega]; exact triple)
  apply Classical.byContradiction
  intro no
  apply miss
  apply ordinary (by omega) (by omega) (by omega)
  · rw [show x-1-1 = x-2 by omega]
    exact right (by omega) h
  rwa [show x-1-4 = x-5 by omega]

/-- The loss at 6n-5 rules out 18n-15. If 18n-10 were losing,
18n-7 would force 18n-8 to lose. Then 18n-11 would have no
losing option although it can be reached from 18n-10. -/
private theorem ten (hn : 0 < n) (small : L (6*n)) (mid : L (18*n)) :
    ¬ Z 1 (18*n-10) := by
  have five := pair (x := 6*n) (by omega) (by omega) small
    (by rw [show 3*(6*n) = 18*n by omega]; exact mid)
  have fifteen : ¬ Z 1 (18*n-15) := by
    intro z
    apply quotient_ne (Or.inr rfl) (by omega : 0 < 6*n-5) _ five
    rwa [show 3*(6*n-5) = 18*n-15 by omega]
  intro hit
  have eleven : ¬ Z 1 (18*n-11) := by
    rw [show 18*n-11 = 18*n-10-1 by omega]
    exact sub_u_ne (by decide) (by omega) hit
  have seven : ¬ Z 1 (18*n-7) := by
    rw [show 18*n-7 = 18*n-3-4 by omega]
    exact sub_v_ne (by decide) (by omega) mid
  have eight : Z 1 (18*n-8) := by
    apply Classical.byContradiction
    intro no
    apply seven
    apply ordinary (by omega) (by omega) (by omega)
    · rwa [show 18*n-7-1 = 18*n-8 by omega]
    rwa [show 18*n-7-4 = 18*n-11 by omega]
  apply eleven
  apply ordinary (by omega) (by omega) (by omega)
  · rw [show 18*n-11-1 = 18*n-8-4 by omega]
    exact sub_v_ne (by decide) (by omega) eight
  rwa [show 18*n-11-4 = 18*n-15 by omega]

theorem halve (hn : 0 < n) (small : L (6*n)) (mid : L (18*n)) (big : L (54*n)) :
    L (9*n) := by
  have five := pair (x := 18*n) (by omega) (by omega) mid
    (by rw [show 3*(18*n) = 54*n by omega]; exact big)
  have miss : ¬ Z 1 (18*n-6) := by
    rw [show 18*n-6 = 18*n-5-1 by omega]
    exact sub_u_ne (by decide) (by omega) five
  have a : ¬ Z 1 (18*n-6-4) := by
    rw [show 18*n-6-4 = 18*n-10 by omega]
    exact ten hn small mid
  have b : ¬ Z 1 (18*n-6-1) := by
    rw [show 18*n-6-1 = 18*n-3-4 by omega]
    exact sub_v_ne (by decide) (by omega) mid
  rcases gate_cases (gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
    (by omega : 4 ≤ 18*n-6) miss a b) with ⟨_,h⟩|⟨_,h⟩
  · rw [show (18*n-6)/2 = 9*n-3 by omega] at h
    exact h
  rw [show (18*n-6)/3 = 6*n-2 by omega] at h
  exact (right (by omega : 3 ≤ 6*n) small h).elim

theorem Line.down (h : Line (2*d)) (hd : 0 < d) (tri : 3 ∣ d) : Line (3*d) := by
  intro m hm
  obtain ⟨k,rfl⟩ := tri
  have pos : 0 < k*m := Nat.mul_pos (by omega) hm
  have eq (c : Nat) : 2*(3*k)*(c*m) = 6*((c*(k*m))) := by
    rw [show 6 = 2*3 by decide]
    ac_rfl
  rw [show 3*(3*k)*m = 9*(k*m) by rw [Nat.mul_assoc 3, Nat.mul_assoc 3]; omega]
  apply halve pos
  · have z := h (1*m) (by omega)
    rw [eq 1,Nat.one_mul] at z
    exact z
  · have z := h (3*m) (by omega)
    rw [eq 3,show 6*(3*(k*m)) = 18*(k*m) by omega] at z
    exact z
  have z := h (9*m) (by omega)
  rw [eq 9,show 6*(9*(k*m)) = 54*(k*m) by omega] at z
  exact z

theorem Line.strip (h : Line (2^a*b)) (hb : 0 < b) (tri : 3 ∣ b) :
    Line (3^a*b) := by
  induction a generalizing b with
  | zero => simpa using h
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have next := h.down (Nat.mul_pos (Nat.pow_pos (by decide)) hb)
      (Nat.dvd_mul_left_of_dvd tri _)
    rw [show 3*(2^a*b) = 2^a*(3*b) by ac_rfl] at next
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact ih next (by omega) (Nat.dvd_mul_right _ _)

private theorem decomposition (hd : 0 < d) (tri : 3 ∣ d) :
    ∃ a b : Nat, 0 < b ∧ 3 ∣ b ∧ ¬ 2 ∣ b ∧ d = 2^a*b := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases even : 2 ∣ d
    · obtain ⟨a,b,hb,t,o,e⟩ := ih (d/2) (by omega) (by omega) (by omega)
      refine ⟨a+1,b,hb,t,o,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← e]
      omega
    exact ⟨0,d,hd,tri,even,by simp⟩

theorem Line.odd (h : Line d) (hd : 0 < d) (tri : 3 ∣ d) :
    ∃ b : Nat, 0 < b ∧ 3 ∣ b ∧ ¬ 2 ∣ b ∧ Line b := by
  obtain ⟨a,b,hb,t,o,rfl⟩ := decomposition hd tri
  have odd : ¬ 2 ∣ 3^a*b := by
    clear h hd tri
    induction a with
    | zero => simpa
    | succ k ih =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
  exact ⟨3^a*b,Nat.mul_pos (Nat.pow_pos (by decide)) hb,
    Nat.dvd_mul_left_of_dvd t _,odd,h.strip hb t⟩

private theorem one (big : 3 ≤ x) (h : L x) : ¬ Z 1 (x+1) := by
  rw [show x+1 = x-3+4 by omega]
  exact add_v_ne (by decide) h

theorem Line.seed (h : Line d) (hd : 0 < d) (tri : 3 ∣ d) (odd : ¬ 2 ∣ d)
    (hn : 0 < n) : Seed 1 (d*n) := by
  have lower (m : Nat) (hm : 0 < m) : 3 ≤ d*m :=
    Nat.le_trans (Nat.le_of_dvd hd tri) (Nat.le_mul_of_pos_right _ hm)
  have min := lower n hn
  have dvd : 3 ∣ d*n := Nat.dvd_mul_right_of_dvd tri _
  change Z 1 (d*n+2)
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4)
    (by omega : 4 ≤ d*n+2)).mpr
  refine ⟨?_,?_,?_⟩
  · rw [show d*n+2-4 = d*n-2 by omega]
    exact right min (h n hn)
  · rw [show d*n+2-1 = d*n+1 by omega]
    exact one min (h n hn)
  intro gate
  rcases gate_cases gate with ⟨even,z⟩|⟨div,_⟩
  · have twice : 2 ∣ d*n := by omega
    have en : 2 ∣ n := by
      have r := Nat.mul_mod d n 2
      rw [show d%2 = 1 by omega] at r
      simp at r
      omega
    obtain ⟨m,rfl⟩ := en
    rw [show d*(2*m) = 2*(d*m) by ac_rfl,
      show (2*(d*m)+2)/2 = d*m+1 by omega] at z
    exact one (lower m (by omega)) (h m (by omega)) z
  omega

theorem Line.mult (h : Line d) (ha : 0 < a) : Line (a*d) := by
  intro m hm
  rw [show a*d*m = d*(a*m) by ac_rfl]
  exact h _ (Nat.mul_pos ha hm)

theorem Line.odd_step (h : Line d) (hd : 0 < d) :
    ∃ b : Nat, 0 < b ∧ 3 ∣ b ∧ ¬ 2 ∣ b ∧ Line b :=
  (h.mult (by decide : 0 < 3)).odd (by omega) (Nat.dvd_mul_right _ _)

theorem Line.pointwise (h : Line d) (hd : 0 < d) : Rank.Pointwise 1 4 := by
  obtain ⟨b,hb,t,o,all⟩ := h.odd_step hd
  have line : SeedLine 1 b := by
    intro x hx
    rw [show 30*(b*x) = b*(30*x) by ac_rfl]
    exact all.seed hb t o (by omega)
  exact line.pointwise hb (by unfold Rank.Star; omega)

end IMark.Long.Pulse.Left
