import IMark.Research.PulseRuns

/-!
# Exact lengths of maximal runs on the column 6n+5

Every positive length up to the relevant maximum is attained with the
opposite outcome immediately before and immediately after the run. The
certificate generation is separate from the kernel-checked statements.
-/

namespace IMark.Long.Pulse.Sixth

open Sparse

/-- A positive run with both boundaries present and of the other colour. -/
def MaximalRun (u n k : Nat) (z : Bool) : Prop :=
  0<n ∧ 0<k ∧ Run u n k z ∧ (Loss u (n-1) ↔ z=false) ∧ (Loss u (n+k) ↔ z=false)

namespace Table

private structure Entry where
  idx : Nat
  len : Nat
  bit : Bool

private def At (p : Window) (m : Nat) (z : Bool) :=
  p.start ≤ 6*m+5 ∧ 6*m+5 < p.start+p.size ∧
  (p.bits.testBit (6*m+5-p.start)=true ↔ z=true)

private instance (p : Window) (m : Nat) (z : Bool) : Decidable (At p m z) := by
  unfold At; infer_instance

private def Reads (p : Window) (e : Entry) :=
  0<e.idx ∧ 0<e.len ∧
  (∀ i ∈ List.range e.len, At p (e.idx+i) e.bit) ∧
  At p (e.idx-1) (!e.bit) ∧ At p (e.idx+e.len) (!e.bit)

private instance (p : Window) (e : Entry) : Decidable (Reads p e) := by
  unfold Reads; infer_instance

private def Valid (u : Nat) (lines : List Line) (es : List Entry) :=
  checked u (5-u) lines = true ∧ ∀ e ∈ es, Reads (get lines 0) e

private instance (u : Nat) (ls : List Line) (es : List Entry) : Decidable (Valid u ls es) := by
  unfold Valid; infer_instance

private def Good (u : Nat) (es : List Entry) :=
  ∀ e ∈ es, MaximalRun u e.idx e.len e.bit

private theorem sound {u : Nat} (star : u=1 ∨ u=2)
    (lines : List Line) (es : List Entry) (ok : Valid u lines es) : Good u es := by
  let p := get lines 0
  have h : Known u (5-u) p := checked_sound (by omega) (by omega) ok.1 0
  have atpos (m : Nat) (z : Bool) (hit : At p m z) : Loss u m ↔ z=true := by
    obtain ⟨lo,hi,x⟩ := hit
    have y := h (6*m+5-p.start) (by omega)
    rw [show p.start+(6*m+5-p.start)=6*m+5 by omega] at y
    exact y.symm.trans x
  intro e mem
  obtain ⟨i,j,run,l,r⟩ := ok.2 e mem
  refine ⟨i,j,fun t ht => atpos _ _ (run t (List.mem_range.mpr ht)),?_,?_⟩
  · simpa only [Bool.not_eq_true'] using atpos _ _ l
  · simpa only [Bool.not_eq_true'] using atpos _ _ r

private theorem join {u : Nat} {es fs : List Entry} (l : Good u es) (r : Good u fs) :
    Good u (es++fs) := by
  intro e h
  exact (List.mem_append.mp h).elim (l e) (r e)

private def Covers (es : List Entry) (k : Nat) (z : Bool) :=
  ∀ j ∈ List.range k, ∃ e ∈ es, e.len=j+1 ∧ e.bit=z

private instance (es : List Entry) (k : Nat) (z : Bool) : Decidable (Covers es k z) := by
  unfold Covers; infer_instance

private theorem pick {u k n : Nat} {z : Bool} {es : List Entry}
    (l : Good u es) (h : Covers es k z) (lo : 0<n) (up : n≤k) :
    ∃ a, MaximalRun u a n z := by
  obtain ⟨e,mem,m,b⟩ := h (n-1) (List.mem_range.mpr (by omega))
  have g := l e mem
  rw [m,b,Nat.sub_add_cancel lo] at g
  exact ⟨_,g⟩

private def sample0 : List Entry :=
  [⟨148756,1,false⟩,
   ⟨148745,2,false⟩,
   ⟨148892,3,false⟩,
   ⟨148748,4,false⟩,
   ⟨148865,7,false⟩,
   ⟨148747,1,true⟩,
   ⟨148855,2,true⟩]

set_option maxHeartbeats 18000000 in
private def data0 : List Line :=
  (sparse% 1 4 from 1784928 length 1824 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked0 : Good 1 sample0 :=
  sound (by decide) data0 _ (by decide +kernel)

private def sample1 : List Entry :=
  [⟨102782,5,false⟩,
   ⟨102791,6,false⟩]

set_option maxHeartbeats 18000000 in
private def data1 : List Line :=
  (sparse% 1 4 from 1233372 length 204 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked1 : Good 1 sample1 :=
  sound (by decide) data1 _ (by decide +kernel)

private def sample2 : List Entry :=
  [⟨1125569901,8,false⟩]

set_option maxHeartbeats 18000000 in
private def data2 : List Line :=
  (sparse% 1 4 from 13506838800 length 120 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked2 : Good 1 sample2 :=
  sound (by decide) data2 _ (by decide +kernel)

private def sample3 : List Entry :=
  [⟨2105085,9,false⟩]

set_option maxHeartbeats 18000000 in
private def data3 : List Line :=
  (sparse% 1 4 from 25261008 length 132 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked3 : Good 1 sample3 :=
  sound (by decide) data3 _ (by decide +kernel)

private def sample4 : List Entry :=
  [⟨29730,1,false⟩,
   ⟨29695,2,false⟩,
   ⟨29660,3,false⟩,
   ⟨29732,4,false⟩,
   ⟨29731,1,true⟩,
   ⟨29658,2,true⟩,
   ⟨29697,3,true⟩,
   ⟨29717,4,true⟩,
   ⟨29777,6,true⟩]

set_option maxHeartbeats 18000000 in
private def data4 : List Line :=
  (sparse% 2 3 from 355884 length 1524 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked4 : Good 2 sample4 :=
  sound (by decide) data4 _ (by decide +kernel)

private def sample5 : List Entry :=
  [⟨315248,5,false⟩,
   ⟨315157,5,true⟩]

set_option maxHeartbeats 18000000 in
private def data5 : List Line :=
  (sparse% 2 3 from 3781872 length 1176 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked5 : Good 2 sample5 :=
  sound (by decide) data5 _ (by decide +kernel)

private def sample6 : List Entry :=
  [⟨81383,6,false⟩]

set_option maxHeartbeats 18000000 in
private def data6 : List Line :=
  (sparse% 2 3 from 976584 length 96 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked6 : Good 2 sample6 :=
  sound (by decide) data6 _ (by decide +kernel)

private def sample7 : List Entry :=
  [⟨87146276884,7,true⟩]

set_option maxHeartbeats 18000000 in
private def data7 : List Line :=
  (sparse% 2 3 from 1045755322596 length 108 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private theorem checked7 : Good 2 sample7 :=
  sound (by decide) data7 _ (by decide +kernel)

private theorem all14 : Good 1 (sample0++sample1++sample2++sample3) :=
  join (join (join checked0 checked1) checked2) checked3

private theorem all23 : Good 2 (sample4++sample5++sample6++sample7) :=
  join (join (join checked4 checked5) checked6) checked7

theorem eight_wins : MaximalRun 1 1125569901 8 false :=
  checked2 ⟨1125569901,8,false⟩ (by simp [sample2])

theorem seven_losses : MaximalRun 2 87146276884 7 true :=
  checked7 ⟨87146276884,7,true⟩ (by simp [sample7])

theorem spectrum14 (k : Nat) (z : Bool) :
    (∃ n, MaximalRun 1 n k z) ↔ 0<k ∧ k≤(if z then 2 else 9) := by
  constructor
  · rintro ⟨n,_,lo,h,_⟩
    exact ⟨lo,(attained14 _ _).mp ⟨n,h⟩⟩
  rintro ⟨lo,up⟩
  cases z <;> exact pick all14 (by decide +kernel) lo up

theorem spectrum23 (k : Nat) (z : Bool) :
    (∃ n, MaximalRun 2 n k z) ↔ 0<k ∧ k≤(if z then 7 else 6) := by
  constructor
  · rintro ⟨n,_,lo,h,_⟩
    exact ⟨lo,(attained23 _ _).mp ⟨n,h⟩⟩
  rintro ⟨lo,up⟩
  cases z <;> exact pick all23 (by decide +kernel) lo up

end Table

end IMark.Long.Pulse.Sixth
