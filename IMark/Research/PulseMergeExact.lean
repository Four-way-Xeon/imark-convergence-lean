import IMark.Research.PulseMergeWin14Six
import IMark.Research.PulseMergeWin14Eight
import IMark.Research.PulseMergeWin23Five
import IMark.Research.PulseMergeWin23Six
import IMark.Research.PulseMergeLoss23Five
import IMark.Research.PulseMergeLoss23Six
import IMark.Research.PulseMergeLoss23Seven
import IMark.Research.PulseMergeRecords

/-!
# Nine exact binary deadlines

Each statement quantifies over every possible occurrence, including a
prefix of a longer run. The same two initial masks prove sharpness in
all cases. The deadline counts updates from the first sampled heap.
-/

namespace IMark.Long.Pulse.Sixth.Merge

variable {u n t k c : Nat} {loss : Bool}

theorem Delay.shorten (w : Delay u n loss c) (h : k ≤ n) : Delay u k loss c := by
  obtain ⟨i,r,f⟩ := w
  exact ⟨i,r.shorten h,f⟩

theorem sharp (pos : 0<c) (upper : Deadline u k loss c) (lower : Delay u k loss c) (t : Nat) :
    Deadline u k loss t ↔ c ≤ t := ⟨minimal pos lower,upper.later⟩

theorem win14_6 (t : Nat) : Deadline 1 6 false t ↔ 91 ≤ t :=
  sharp (by decide) Win14Six.bound (Records.best0.shorten (by decide)) t

theorem win14_7 (t : Nat) : Deadline 1 7 false t ↔ 91 ≤ t :=
  sharp (by decide) (Win14Six.bound.more (by decide)) Records.best0 t

theorem win14_8 (t : Nat) : Deadline 1 8 false t ↔ 41 ≤ t :=
  sharp (by decide) Win14Eight.bound (Records.best1.shorten (by decide)) t

theorem win14_9 (t : Nat) : Deadline 1 9 false t ↔ 41 ≤ t :=
  sharp (by decide) (Win14Eight.bound.more (by decide)) Records.best1 t

theorem win23_5 (t : Nat) : Deadline 2 5 false t ↔ 20 ≤ t :=
  sharp (by decide) Win23Five.bound Records.best2 t

theorem win23_6 (t : Nat) : Deadline 2 6 false t ↔ 13 ≤ t :=
  sharp (by decide) Win23Six.bound Records.best3 t

theorem loss23_5 (t : Nat) : Deadline 2 5 true t ↔ 21 ≤ t :=
  sharp (by decide) Loss23Five.bound Records.best4 t

theorem loss23_6 (t : Nat) : Deadline 2 6 true t ↔ 18 ≤ t :=
  sharp (by decide) Loss23Six.bound Records.best5 t

theorem loss23_7 (t : Nat) : Deadline 2 7 true t ↔ 12 ≤ t :=
  sharp (by decide) Loss23Seven.bound Records.best6 t

theorem exact_deadlines (t : Nat) :
    (Deadline 1 6 false t ↔ 91 ≤ t) ∧
    (Deadline 1 7 false t ↔ 91 ≤ t) ∧
    (Deadline 1 8 false t ↔ 41 ≤ t) ∧
    (Deadline 1 9 false t ↔ 41 ≤ t) ∧
    (Deadline 2 5 false t ↔ 20 ≤ t) ∧
    (Deadline 2 6 false t ↔ 13 ≤ t) ∧
    (Deadline 2 5 true t ↔ 21 ≤ t) ∧
    (Deadline 2 6 true t ↔ 18 ≤ t) ∧
    (Deadline 2 7 true t ↔ 12 ≤ t) :=
  ⟨win14_6 t, win14_7 t, win14_8 t, win14_9 t,
    win23_5 t, win23_6 t, loss23_5 t, loss23_6 t, loss23_7 t⟩

end IMark.Long.Pulse.Sixth.Merge
