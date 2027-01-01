import IMark.Research.Skip23Local

/-!
# Ternary descent with missing observations

The top centre requires B and E. Below it, an observation can be
omitted at any level if the two preceding levels carry E. A spare
observation at the immediately preceding level can instead replace
the earlier one. In particular we can omit one level out of every
three, independently of the total length.
-/

namespace IMark.Long.Skip23

open GrowthLadder23 ThreeBridge23

variable {x j N : Nat}

theorem strong_of_interior (h : Interior x) : Strong x := ⟨h.1,.inl h.2.2⟩

theorem Strong.endpoint (h : Strong x) : End x := ⟨h.1,.inr h.2⟩

theorem strengthen (hx : 0 < x) (hd : 288 ∣ x)
    (h : Strong (3*x)) (e : Extra x) : Interior x := by
  obtain ⟨q,hq⟩ := hd
  have a : 0 < 96*q := by omega
  have d : 24 ∣ 96*q := by omega
  rw [show 3*x=9*(96*q) by omega] at h
  rw [show x=3*(96*q) by omega] at e ⊢
  exact (descend a d h.endpoint e).2

/-- The lower level k+1 uses one of the observations at +12,+22.
A second observation can come from level k or level k+1. -/
def Observed (x j : Nat) :=
  Extra (level x j) ∨ ∃ k, j=k+2 ∧ Extra (level x (k+1)) ∧
    (Extra (level x k) ∨ Spare (level x (k+1)))

private theorem triple_step (x k : Nat) : level x (k+3) = 27*level x k := by
  rw [step,step,step]
  omega

theorem recover (hx : 0 < x) (hd : 288 ∣ x)
    (h : Strong (level x (j+1))) (e : Observed x j) : Interior (level x j) := by
  apply strengthen (x := level x j) (Nat.mul_pos (Nat.pow_pos (by decide)) hx)
    (Nat.dvd_mul_left_of_dvd hd _) (by rwa [← step])
  rcases e with e | ⟨k,rfl,a,b⟩
  · exact e
  rw [triple_step] at h
  rw [step] at a b
  have hx' : 0 < level x k := Nat.mul_pos (Nat.pow_pos (by decide)) hx
  have hd' : 288 ∣ level x k := Nat.dvd_mul_left_of_dvd hd _
  left
  rw [step,step,show 3*(3*level x k)=9*level x k by omega]
  exact repair hx' hd' h a b

/-- Any number of supported omissions can be filled simultaneously.
The conclusion supplies both offsets −18 and +12 in every lower row. -/
theorem chain (hx : 0 < x) (hd : 288 ∣ x) (h : Strong (level x N))
    (e : ∀ j, j < N → Observed x j) :
    ∀ j, j < N → Interior (level x j) := by
  induction N with
  | zero => intro j hj;omega
  | succ n ih =>
    have ht := recover hx hd h (e n (by omega))
    intro j hj
    by_cases eq : j=n
    · rwa [eq]
    exact ih (strong_of_interior ht) (fun i hi => e i (by omega)) j (by omega)

theorem two_in_three (hx : 0 < x) (hd : 288 ∣ x) (h : Strong (level x N))
    (e : ∀ j, j < N → j%3 ≠ 2 → Extra (level x j)) :
    ∀ j, j < N → Interior (level x j) := by
  apply chain hx hd h
  intro j hj
  by_cases r : j%3=2
  · exact .inr ⟨j-2,by omega,e _ (by omega) (by omega),.inl (e _ (by omega) (by omega))⟩
  exact .inl (e _ hj r)

/-- With a spare, the observations may skip every even positive level. -/
theorem alternating (hx : 0 < x) (hd : 288 ∣ x) (h : Strong (level x N))
    (first : Extra x)
    (e : ∀ j, j < N → j%2=1 → Extra (level x j) ∧ Spare (level x j)) :
    ∀ j, j < N → Interior (level x j) := by
  apply chain hx hd h
  intro j hj
  by_cases z : j=0
  · left
    simpa [z,level] using first
  by_cases r : j%2=1
  · exact .inl (e _ hj r).1
  obtain ⟨a,b⟩ := e (j-2+1) (by omega) (by omega)
  exact .inr ⟨j-2,by omega,a,.inr b⟩

theorem obstruction (hx : 0 < x) (hd : 288 ∣ x) (h : Strong (level x N))
    (bad : ¬ Both x) :
    ∃ j, j < N ∧ j%3 ≠ 2 ∧ ¬ Extra (level x j) := by
  by_cases hz : N=0
  · rw [hz] at h
    exact False.elim (bad (by simpa [level] using h.1))
  apply Classical.byContradiction
  intro no
  have good : ∀ j, j < N → j%3 ≠ 2 → Extra (level x j) := by
    intro j hj r
    exact Classical.byContradiction fun f => no ⟨j,hj,r,f⟩
  apply bad
  simpa [level] using (two_in_three hx hd h good 0 (by omega)).1

end IMark.Long.Skip23
