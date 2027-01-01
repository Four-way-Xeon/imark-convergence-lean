import IMark.Research.Branch23Proof
import IMark.Research.GrowthLadder23

/-!
# Six possible continuations of a hit

A hit is a zero at either neighbour of 180q. A zero at 30q-1
supplies such a hit by a direct argument, as does a zero at 180q.
All statements concern the original game.
-/

namespace IMark.Long.Branch23

open Tracks GrowthLadder23

def Hit (q : Nat) := value 2 3 (180*q-1) = 0 ∨ value 2 3 (180*q+1) = 0

def Next (q t : Nat) := t = 2*q ∨ t = 3*q ∨ t = 6*q ∨
  t = 18*q-1 ∨ t = 36*q-1 ∨ t = 18*q+1

variable {q x t : Nat}

private theorem avoid (p : Quiet (6*x)) (hx : 0 < x) :
    value 2 3 (3*x-1) ≠ 0 := by
  have h := p.left (by omega) (by omega)
  intro z
  apply quotient_ne (.inl rfl) (by omega) _ z
  rw [show 2*(3*x-1) = 6*x-2 by omega]
  exact h.2

/-- A left-hand zero at x survives on at least one side of 6x. -/
theorem six (hx : 0 < x) (dv : 6 ∣ x) (z : value 2 3 (x-1) = 0) :
    value 2 3 (6*x-1) = 0 ∨ value 2 3 (6*x+1) = 0 := by
  apply Classical.byContradiction
  intro no
  have quiet : Quiet (6*x) := ⟨fun h => no (.inl h),fun h => no (.inr h)⟩
  have l := quiet.left (by omega) (by omega)
  have a : value 2 3 (3*x-3) ≠ 0 := by
    intro e
    apply quotient_ne (.inr rfl) (by omega) _ z
    rwa [show 3*(x-1) = 3*x-3 by omega]
  have b : value 2 3 (2*x-2) ≠ 0 := by
    intro e
    apply quotient_ne (.inl rfl) (by omega) _ z
    rwa [show 2*(x-1) = 2*x-2 by omega]
  have f := win (by omega) (by omega) (avoid quiet hx)
  rw [show 3*x-1-2 = 3*x-3 by omega,show 3*x-1-3 = 3*x-4 by omega] at f
  have c := f.resolve_left a
  have d : value 2 3 (6*x-8) ≠ 0 := by
    intro e
    apply quotient_ne (.inl rfl) (by omega) _ c
    rwa [show 2*(3*x-4) = 6*x-8 by omega]
  have g := sub_v_ne (by decide : 0 < 3) (by omega) l.1
  rw [show 6*x-3-3 = 6*x-6 by omega] at g
  have nine : value 2 3 (6*x-9) = 0 := by
    apply Classical.byContradiction
    intro nh
    apply g
    refine (real_zero_iff (by decide) (by decide) (by omega)).mpr ⟨?_,?_,?_⟩
    · rwa [show 6*x-6-3 = 6*x-9 by omega]
    · rwa [show 6*x-6-2 = 6*x-8 by omega]
    intro gate
    rcases gate_cases gate with ⟨_,e⟩|⟨_,e⟩
    · rw [show (6*x-6)/2 = 3*x-3 by omega] at e
      exact a e
    · rw [show (6*x-6)/3 = 2*x-2 by omega] at e
      exact b e
  apply sub_u_ne (by decide : 0 < 2) (by omega) l.2
  rw [show 6*x-2-2 = 6*x-4 by omega]
  refine (real_zero_iff (by decide) (by decide) (by omega)).mpr ⟨?_,?_,?_⟩
  · rw [show 6*x-4-3 = 6*x-9+2 by omega]
    exact add_u_ne (by decide) nine
  · rwa [show 6*x-4-2 = 6*x-6 by omega]
  intro gate
  rcases gate_cases gate with ⟨_,e⟩|⟨d,_⟩
  · rw [show (6*x-4)/2 = 3*x-4+2 by omega] at e
    exact add_u_ne (by decide) c e
  omega

theorem seed (hq : 0 < q) (z : value 2 3 (30*q-1) = 0) : Hit q := by
  have g := six (by omega) (by omega) z
  rwa [show 6*(30*q) = 180*q by omega] at g

theorem centre (hq : 0 < q) (z : value 2 3 (180*q) = 0) : Hit q := by
  apply Classical.byContradiction
  intro no
  have p : Quiet (180*q) := ⟨fun e => no (.inl e),fun e => no (.inr e)⟩
  exact sub_u_ne (by decide : 0 < 2) (by omega) z (p.left (by omega) (by omega)).2

theorem Hit.later (hq : 0 < q) (h : Hit q) : ∃ t, Next q t ∧ Hit t := by
  rcases h with l|r
  · have e := six (by omega) (by omega) l
    rw [show 6*(180*q) = 180*(6*q) by omega] at e
    exact ⟨_,.inr (.inr (.inl rfl)),e⟩
  rw [show 180*q+1 = 180*(q-1)+181 by omega] at r
  obtain ⟨p,hp,z⟩ := Check.passage _ r
  simp only [Check.tests,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [ResidueHits.Point.atIndex] at z
  · exact ⟨2*q,.inl rfl,.inr (by rwa [show 180*(2*q)+1 = 360*(q-1)+361 by omega])⟩
  · exact ⟨3*q,.inr (.inl rfl),.inr (by rwa [show 180*(3*q)+1 = 540*(q-1)+541 by omega])⟩
  · exact ⟨6*q,.inr (.inr (.inl rfl)),.inl
      (by rwa [show 180*(6*q)-1 = 1080*(q-1)+1079 by omega])⟩
  · exact ⟨6*q,.inr (.inr (.inl rfl)),.inr
      (by rwa [show 180*(6*q)+1 = 1080*(q-1)+1081 by omega])⟩
  · refine ⟨18*q-1,.inr (.inr (.inr (.inl rfl))),seed (by omega) ?_⟩
    rwa [show 30*(18*q-1)-1 = 540*(q-1)+509 by omega]
  · refine ⟨36*q-1,.inr (.inr (.inr (.inr (.inl rfl)))),seed (by omega) ?_⟩
    rwa [show 30*(36*q-1)-1 = 1080*(q-1)+1049 by omega]
  · refine ⟨18*q+1,.inr (.inr (.inr (.inr (.inr rfl)))),?_⟩
    have a : value 2 3 (3*(1080*(q-1)+1140)-3) ≠ 0 := by
      intro b
      apply quotient_ne (.inr rfl) (by omega) _ z
      rwa [show 3*(1080*(q-1)+1139) = 3*(1080*(q-1)+1140)-3 by omega]
    apply Classical.byContradiction
    intro no
    have p : Quiet (180*(18*q+1)) := ⟨fun e => no (.inl e),fun e => no (.inr e)⟩
    rw [show 3*(1080*(q-1)+1140) = 180*(18*q+1) by omega] at a
    exact a (p.left (by omega) (by omega)).1

theorem Next.bounds (hq : 0 < q) (h : Next q t) : 2*q ≤ t ∧ t ≤ 36*q := by
  unfold Next at h
  omega

end IMark.Long.Branch23
