import IMark.Research.Transfer14FrontEightBook2
import IMark.Research.Transfer14FrontEightCount
import IMark.Research.Transfer14FrontEightSchedule

/-!
# Eight-term streams or a protected grid in the (1,4) game

The three local tests and the propagation argument are unconditional.
The coverage, counting and joint recurrence conclusions require a
uniform bound. The multiplier and displacement can depend on the
input, or they can be frozen for all finite prefixes of a countable
family by passing to recurrent sets of parameters.
-/

namespace IMark.Long.Train.Eight

open Cone ProtectedGrid Choices

variable {n h w k c x d : Nat}

theorem checked : CheckPush := fun _ h => Test2.impossible h

/-- In the absence of an eight-term stream in the local windows, a
zero one step of length five back propagates to both quotients. -/
theorem push (g : Good n) (s : Signal n) : Signal (Q n 1 1) ∧ Signal (Q n 2 1) := by
  obtain ⟨x,rfl⟩ := g
  exact x.push checked s

/-- A whole interior square is filled with signals. -/
theorem sector (hh : 35 ≤ h) (z : value 1 4 (Dilate w h) = 0)
    (absent : ¬ NearScale w h) :
    Box Signal (Q (Dilate w h) (3*w) (2*w)) w w := by
  have r := room hh absent
  have p := basis.propagate (test checked).push r ((test checked).start _ (Box.base r) z)
  rwa [show 3*w = basis.left w by simp [basis,Basis.left]; omega,
    show 2*w = basis.low w by simp [basis,Basis.low]; omega]

/-- At depth k the second alternative protects an interval of length
4·2^k. It obstructs synchronization through the diamond argument. -/
theorem alternative (hh : 35 ≤ h) (z : value 1 4 (Dilate (k+4) h) = 0) :
    NearScale (k+4) h ∨ ∃ m r, Marked 1 4 k m r :=
  alternative_of_check checked hh z

theorem delay (hh : 35 ≤ h) (z : value 1 4 (Dilate (k+6) h) = 0)
    (absent : ¬ NearScale (k+6) h) (hc : PaperBound 1 4 c) : 4*2^k < c+44 := by
  rcases alternative (k := k+2) hh z with t|⟨_,_,m⟩
  · exact False.elim (absent t)
  exact m.bound (Or.inl ⟨rfl,rfl⟩) hc

theorem stream_cover (hc : PaperBound 1 4 c) (hx : 0 < x) :
    ∃ s m, Slope c s ∧ s*x ≤ m+205 ∧ m ≤ s*x+285 ∧ m%5 = (s*x)%5 ∧ Stream m :=
  raw_of_check checked hc hx

theorem eight_cover (hc : PaperBound 1 4 c) (hx : 0 < x) :
    ∃ s m, Slope c s ∧ s*x ≤ m+41 ∧ m ≤ s*x+57 ∧ Run 1 4 m 8 :=
  cover_of_check checked hc hx

/-- There are two disjoint classes of witnesses, on and off the
multiples of five. The separation within either class is at least 374. -/
theorem stream_count (hc : PaperBound 1 4 c) (N : Nat) (hd : d = 4 ∨ d = 5) :
    ∃ L, L.length = (N-320)/(150*limit c) ∧ Catalogue N d L :=
  count_of_check checked hc N hd

theorem stream_schedule (hc : PaperBound 1 4 c) :
    Schedule Stream (Slope c) 99 5 205 :=
  stream_schedule_of_check checked hc

theorem eight_schedule (hc : PaperBound 1 4 c) :
    Schedule (fun m => Run 1 4 m 8) (Slope c) 99 1 41 :=
  eight_schedule_of_check checked hc

theorem no_bound_of_holes
    (holes : ∀ D, ∃ x, 0 < x ∧ ∀ a b, 3 ≤ a → 3 ≤ b → 2^a*3^b ≤ D →
      ∀ m, 2^a*3^b*x ≤ m+41 → m ≤ 2^a*3^b*x+57 → ¬ Run 1 4 m 8) :
    ¬ ∃ c, PaperBound 1 4 c := by
  rintro ⟨c,hc⟩
  obtain ⟨x,hx,empty⟩ := holes (limit c)
  obtain ⟨_,m,⟨cap,a,b,ha,hb,rfl⟩,lo,hi,h⟩ := eight_cover hc hx
  exact empty a b ha hb cap m lo hi h

end IMark.Long.Train.Eight
