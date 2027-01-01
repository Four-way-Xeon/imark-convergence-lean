import IMark.Research.PulseResetProof
import IMark.Research.Transfer14Delay
import IMark.Research.Transfer23

/-!
# From four sample values to a bound for every start

The ten or twelve comparisons force losses at three exact affine
heaps. In game 1,4 the forced gates are three steps apart. The
unguarded intervening heap at offset 55 is coprime to six. The
last four outputs are therefore fixed as 0,1,0,0. In game 2,3
three consecutive gates suffice.

If every interval of C test indices contains a return, this gives
a bound of 180*C+499 or 360*C+689 on the full game.
-/

namespace IMark.Long.Pulse

open Rank
open ScaleChange (Rare)

variable {u v n a C : Nat} {p : Nat → Bool}

def Frequent (u C : Nat) := ∀ A, ∃ n, A ≤ n ∧ n < A+C ∧ Returns u n

def budget (u C : Nat) := if u = 1 then 180*C+499 else 360*C+689

theorem Returns.hit (g : u = 1 ∨ u = 2) (h : Returns u n) : TripleHit u n := by
  rcases g with rfl|rfl
  · exact ResetTest.sound (.inl rfl) ResetTest.firstChecked h
  exact ResetTest.sound (.inr rfl) ResetTest.secondChecked h

private theorem blocked {d x : Nat} (hd : d = 2 ∨ d = 3)
    (hx : 0 < x) (z : value u v x = 0) : block u v 0 (d*x) = true := by
  rw [block,decide_eq_true_eq]
  right
  have div : x ∈ divisions [2,3] (d*x) := mem_divisions.mpr
    ⟨d,by simp [hd],by omega,Nat.mul_pos (by omega) hx,Nat.dvd_mul_right _ _,
      Nat.mul_div_cancel_left _ (by omega)⟩
  exact List.mem_map.mpr ⟨x,div,z⟩

theorem TripleHit.frame14 (h : TripleHit 1 n) (hp : Tracks 1 4 a (block 1 4 0) p)
    (ha : a+4 ≤ 180*n+51) : frame 1 p (180*n+54) = pack false true false false := by
  change Z 1 (60*n+17) ∧ Z 1 (60*n+19) ∧ Z 1 (90*n+27) at h
  obtain ⟨l,r,m⟩ := h
  have g₁ : block 1 4 0 (180*n+51) = true := by
    rw [show 180*n+51 = 3*(60*n+17) by omega]
    exact blocked (Or.inr rfl) (by omega) l
  have g₂ : block 1 4 0 (180*n+54) = true := by
    rw [show 180*n+54 = 2*(90*n+27) by omega]
    exact blocked (Or.inl rfl) (by omega) m
  have g₃ : block 1 4 0 (180*n+57) = true := by
    rw [show 180*n+57 = 3*(60*n+19) by omega]
    exact blocked (Or.inr rfl) (by omega) r
  have free : block 1 4 0 (180*n+55) = false := by
    rw [block,decide_eq_false_iff_not]
    rintro (e|e)
    · omega
    rcases IMark.Long.Tracks.gate_cases e with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have one : p (180*n+51) = false := by rw [hp _ (by omega),g₁]; rfl
  have two : p (180*n+54) = false := by rw [hp _ (by omega),g₂]; rfl
  have three : p (180*n+55) = true := by
    rw [hp _ (by omega),free,show 180*n+55-1 = 180*n+54 by omega,two,
      show 180*n+55-4 = 180*n+51 by omega,one]
    rfl
  have four : p (180*n+56) = false := by
    rw [hp _ (by omega),show 180*n+56-1 = 180*n+55 by omega,three]
    simp
  have five : p (180*n+57) = false := by rw [hp _ (by omega),g₃]; rfl
  change pack (p (180*n+54)) (p (180*n+55)) (p (180*n+56)) (p (180*n+57)) = _
  rw [two,three,four,five]

theorem TripleHit.frame23 (h : TripleHit 2 n) (hp : Tracks 2 3 a (block 2 3 0) p)
    (ha : a+3 ≤ 180*n+50) : frame 2 p (180*n+50) = pack false false false false := by
  change Z 2 (90*n+25) ∧ Z 2 (90*n+26) ∧ Z 2 (60*n+17) at h
  obtain ⟨l,r,m⟩ := h
  have g₁ : block 2 3 0 (180*n+50) = true := by
    rw [show 180*n+50 = 2*(90*n+25) by omega]
    exact blocked (Or.inl rfl) (by omega) l
  have g₂ : block 2 3 0 (180*n+51) = true := by
    rw [show 180*n+51 = 3*(60*n+17) by omega]
    exact blocked (Or.inr rfl) (by omega) m
  have g₃ : block 2 3 0 (180*n+52) = true := by
    rw [show 180*n+52 = 2*(90*n+26) by omega]
    exact blocked (Or.inl rfl) (by omega) r
  change pack false (p (180*n+50)) (p (180*n+51)) (p (180*n+52)) = _
  rw [hp _ (by omega),hp (180*n+51) (by omega),hp (180*n+52) (by omega),g₁,g₂,g₃]
  rfl

theorem Frequent.sync14 (h : Frequent 1 C) : Sync 1 4 (180*C+6) (block 1 4 0) := by
  intro a p q hp hq m hm
  obtain ⟨n,lo,hi,ok⟩ := h ((a+132)/180)
  have hit := ok.hit (.inl rfl)
  have eq := (hit.frame14 hp (by omega)).trans (hit.frame14 hq (by omega)).symm
  exact same_of_frame (.inl ⟨rfl,rfl⟩) hp hq (by omega) (Nat.le_refl _) eq m (by omega)

theorem Frequent.sync23 (h : Frequent 2 C) : Sync 2 3 (180*C+2) (block 2 3 0) := by
  intro a p q hp hq m hm
  obtain ⟨n,lo,hi,ok⟩ := h ((a+132)/180)
  have hit := ok.hit (.inr rfl)
  have eq := (hit.frame23 hp (by omega)).trans (hit.frame23 hq (by omega)).symm
  exact same_of_frame (.inr ⟨rfl,rfl⟩) hp hq (by omega) (Nat.le_refl _) eq m (by omega)

theorem Frequent.uniform (g : Star u v) (h : Frequent u C) :
    PaperBound u v (budget u C) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bound_of_zero14_tight h.sync14
  rw [show budget 2 C = 2*(180*C+2)+685 by change 360*C+689 = _; omega]
  exact bound_of_zero23 h.sync23

theorem gaps_of_no_bound (g : Star u v) (no : ¬ ∃ c, PaperBound u v c) (C : Nat) :
    ∃ A, ∀ n, A ≤ n → n < A+C → ¬ Returns u n := by
  apply Classical.byContradiction
  intro always
  apply no
  refine ⟨_,Frequent.uniform (C := C) g ?_⟩
  intro A
  apply Classical.byContradiction
  intro bad
  exact always ⟨A,fun n lo hi hit => bad ⟨n,lo,hi,hit⟩⟩

end IMark.Long.Pulse
