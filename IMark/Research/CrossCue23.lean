import IMark.Research.CrossIntervals

/-!
# A finite detector for the second game in the common winning bit

At origin 90*k read six bits near the origin and five further
pairs of adjacent bits. All sixteen are common winning bits. The
test never reads an outcome from a single game in isolation.
-/

namespace IMark.Long.Cross

open Rank Tracks Train Waves23 Rays

variable {k b m n : Nat}

def Bridge (t : Nat) :=
  ¬ Win t ∧ ¬ Win (t+10) ∧ ¬ (Win (t-4) ∧ Win (t-1)) ∧ ¬ (Win (t+9) ∧ Win (t+11))

def Regular (i : Nat) := i = 3 ∨ i = 7 ∨ i = 10 ∨ i = 13 ∨ i = 16

def Cue23 (k : Nat) :=
  Bridge (90*k) ∨ ∃ i, Regular i ∧ Joint 2 3 (18*k+i)

private theorem star : Star 2 3 := .inr ⟨rfl,rfl⟩

theorem bridge_of_three (hm : 0 < m) (align : 6 ∣ m) (z : Triple 2 3 m) :
    Bridge (5*m) := by
  obtain ⟨⟨a,b⟩,c⟩ := z
  rw [show 5*(m+1) = 5*m+5 by omega] at b
  rw [show 5*(m+2) = 5*m+10 by omega] at c
  refine ⟨fun p => p.2 a,fun p => p.2 c,?_,?_⟩
  · rintro ⟨p,q⟩
    have h := gate_dvd (gate_of_ne (u := 2) (v := 3) (by decide) (by decide)
      (by omega) q.2 (by rw [show 5*m-1-3=5*m-4 by omega]; exact p.2)
      (by rw [show 5*m-1-2=5*m-3 by omega]; exact sub_v_ne (by decide) (by omega) a))
    omega
  rintro ⟨p,q⟩
  have h := gate_dvd (gate_of_ne (u := 2) (v := 3) (by decide) (by decide)
    (by omega) q.2 (by rw [show 5*m+11-3=5*m+5+3 by omega]; exact add_v_ne (by decide) b)
    (by rw [show 5*m+11-2=5*m+9 by omega]; exact p.2))
  omega

private theorem regular_offset (r : Nat) (hr : 1 ≤ r) (lt : r < 18) :
    ∃ i, Regular i ∧ r ≤ i+1 ∧ i ≤ r+2 := by
  by_cases a : r ≤ 4
  · exact ⟨3,by unfold Regular; omega,by omega⟩
  by_cases b : r ≤ 8
  · exact ⟨7,by unfold Regular; omega,by omega⟩
  by_cases c : r ≤ 11
  · exact ⟨10,by unfold Regular; omega,by omega⟩
  by_cases d : r ≤ 14
  · exact ⟨13,by unfold Regular; omega,by omega⟩
  exact ⟨16,by unfold Regular; omega,by omega⟩

theorem cue23_of_triple (hm : 0 < m) (z : Triple 2 3 m) : Cue23 (m/18) := by
  by_cases e : 18 ∣ m
  · left
    rw [show 90*(m/18)=5*m by omega]
    exact bridge_of_three hm (by omega) z
  obtain ⟨i,hi,lo,up⟩ := regular_offset (m%18) (by omega) (by omega)
  right
  refine ⟨i,hi,(joint_sample star).contains _ ?_⟩
  rcases (by omega : 18*(m/18)+i+1=m ∨ 18*(m/18)+i=m ∨
      18*(m/18)+i=m+1 ∨ 18*(m/18)+i=m+2) with h|h|h|h
  · apply previous star
    rw [h]
    exact z.1.1
  · rw [h]
    exact (both_sample _ _).center star z.1.1
  · rw [h]
    exact (both_sample _ _).center star z.1.2
  rw [h]
  exact (both_sample _ _).center star z.2

private theorem left_residue (h : Law b) (hn : 6*b ≤ n) (z : L (5*n)) :
    n%18 = 0 ∨ n%18 = 1 := by
  have hit : event (n/2) := by
    by_cases he : 2 ∣ n
    · unfold event
      rwa [show 10*(n/2)=5*n by omega]
    exact ((h.odd _ (by omega)).mp (by rwa [show 10*(n/2)+5=5*n by omega])).1
  obtain ⟨div,low⟩ := (h.even _ (by omega)).mp hit
  have := ((h.even _ (by omega)).mp low).1
  omega

private theorem right_residue (h : Law b) (hn : 12*b ≤ n) (z : R (5*n)) :
    n%36 = 0 ∨ n%36 = 2 := by
  obtain ⟨even,l⟩ := (h.right _ (by omega)).mp z
  have := left_residue h (by omega) l
  omega

private theorem regular_zero (h : Law b) (hn : 36*b ≤ n) (good : Regular (n%18)) :
    value 2 3 (5*n+2) = 0 ∧ value 2 3 (5*n+3) = 0 := by
  unfold Regular at good
  constructor
  · apply (h.two _ (by omega)).mpr
    refine ⟨fun z => ?_,fun e z => ?_,fun e z => ?_⟩
    · have := left_residue h (by omega) z
      omega
    · have := right_residue h (by omega) z
      omega
    have := left_residue h (by omega) z
    omega
  apply (h.three _ (by omega)).mpr
  refine ⟨fun z => ?_,fun e z => ?_,fun e z => ?_⟩
  · have := right_residue h (by omega) z
    omega
  · have := left_residue h (by omega) z
    omega
  have := right_residue h (by omega) z
  omega

/-- On the exceptional tail the two outer pairs force adjacent
doubling levels of the same ternary event, which is impossible. -/
theorem no_bridge (h : Law b) (hn : 12*b ≤ n) (align : 6 ∣ n) : ¬ Bridge (5*n) := by
  rintro ⟨at₀,at₂,left,right⟩
  have pos := h.pos
  have a : value 1 4 (5*n) = 0 :=
    Classical.byContradiction fun ne => at₀ ⟨ne,h.center _ (by omega)⟩
  have c : value 1 4 (5*n+10) = 0 :=
    Classical.byContradiction fun ne => at₂ ⟨ne,
      by rw [show 5*n+10=5*(n+2) by omega]; exact h.center _ (by omega)⟩
  have notR : ¬ R (5*(n-1)) := fun z => by
    have := ((h.right _ (by omega)).mp z).1
    omega
  have hit : event (n/2) := by
    unfold event
    rw [show 10*(n/2)=5*n by omega]
    apply Classical.byContradiction
    intro miss
    apply left
    exact ⟨⟨sub_v_ne (by decide) (by omega) a,
      by rw [show 5*n-4=5*(n-1)+1 by omega]; exact notR⟩,
      sub_u_ne (by decide) (by omega) a,miss⟩
  have notL : ¬ L (5*(n+2)) := fun z => by
    have := left_residue h (by omega) z
    omega
  have hit' : R (5*(n+2)) := by
    apply Classical.byContradiction
    intro miss
    apply right
    exact ⟨⟨by rw [show 5*n+9=5*n+10-1 by omega]; exact sub_u_ne (by decide) (by omega) c,
      by rw [show 5*n+9=5*(n+2)-1 by omega]; exact notL⟩,
      add_u_ne (by decide) c,by rw [show 5*n+11=5*(n+2)+1 by omega]; exact miss⟩
  have z := ((h.right _ (by omega)).mp hit').2
  have res := Sample30.left_sparse h (by omega) z
  have e : event (n/4) := ((h.odd (n/4) (by omega)).mp
    (by rwa [show 10*(n/4)+5 = 5*((n+2)/2) by omega])).1
  exact TernarySamples23.separate h (by omega) e (by rwa [show 2*(n/4) = n/2 by omega])

theorem no_cue23 (h : Law b) (hk : 2*b ≤ k) : ¬ Cue23 k := by
  rintro (z|⟨i,hi,s⟩)
  · apply no_bridge h (n := 18*k) (by omega) (by omega)
    rwa [show 5*(18*k) = 90*k by omega]
  have ok : Regular ((18*k+i)%18) := by unfold Regular at *; omega
  obtain ⟨a,c⟩ := regular_zero h (by omega) ok
  exact signal_off star a c s

end IMark.Long.Cross
