import IMark.Research.PulseMergeWitness

/-!
# Sharp local-delay witnesses in the games with their original opening

Only the last two guesses are exchanged. The quotient windows certify
both the numerical seeds and their last differing outcomes.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

open Sparse
namespace Records

set_option maxHeartbeats 22000000 in
private def trial0 := sparse% 1 4 from 58753135 length 91 seeds 8,4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem pair0 : PairAt 1 9792189 91 :=
  certify 1 9792189 58753135 91 trial0 (by decide) (by decide +kernel) (by decide +kernel)

private def row0 : List Line :=
  (sparse% 1 4 from 117506268 length 84 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem trigger0 : Run 1 9792189 7 false :=
  samples row0 (by decide) (by decide +kernel)

theorem best0 : Delay 1 7 false 91 :=
  pair0.delay trigger0

set_option maxHeartbeats 22000000 in
private def trial1 := sparse% 1 4 from 12630511 length 41 seeds 8,4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem pair1 : PairAt 1 2105085 41 :=
  certify 1 2105085 12630511 41 trial1 (by decide) (by decide +kernel) (by decide +kernel)

theorem best1 : Delay 1 9 false 41 :=
  pair1.delay Examples.win14

set_option maxHeartbeats 22000000 in
private def trial2 := sparse% 2 3 from 1891490 length 20 seeds 4,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem pair2 : PairAt 2 315248 20 :=
  certify 2 315248 1891490 20 trial2 (by decide) (by decide +kernel) (by decide +kernel)

private def row2 : List Line :=
  (sparse% 2 3 from 3782976 length 60 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem trigger2 : Run 2 315248 5 false :=
  samples row2 (by decide) (by decide +kernel)

theorem best2 : Delay 2 5 false 20 :=
  pair2.delay trigger2

set_option maxHeartbeats 22000000 in
private def trial3 := sparse% 2 3 from 488300 length 13 seeds 4,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem pair3 : PairAt 2 81383 13 :=
  certify 2 81383 488300 13 trial3 (by decide) (by decide +kernel) (by decide +kernel)

theorem best3 : Delay 2 6 false 13 :=
  pair3.delay Examples.win23

set_option maxHeartbeats 22000000 in
private def trial4 := sparse% 2 3 from 161348 length 21 seeds 4,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem pair4 : PairAt 2 26891 21 :=
  certify 2 26891 161348 21 trial4 (by decide) (by decide +kernel) (by decide +kernel)

private def row4 : List Line :=
  (sparse% 2 3 from 322692 length 60 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem trigger4 : Run 2 26891 5 true :=
  samples row4 (by decide) (by decide +kernel)

theorem best4 : Delay 2 5 true 21 :=
  pair4.delay trigger4

set_option maxHeartbeats 22000000 in
private def trial5 := sparse% 2 3 from 178664 length 18 seeds 4,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem pair5 : PairAt 2 29777 18 :=
  certify 2 29777 178664 18 trial5 (by decide) (by decide +kernel) (by decide +kernel)

theorem best5 : Delay 2 6 true 18 :=
  pair5.delay Examples.loss23

set_option maxHeartbeats 22000000 in
private def trial6 := sparse% 2 3 from 522877661306 length 12 seeds 4,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem pair6 : PairAt 2 87146276884 12 :=
  certify 2 87146276884 522877661306 12 trial6 (by decide) (by decide +kernel) (by decide +kernel)

theorem best6 : Delay 2 7 true 12 :=
  pair6.delay Examples.seven

end Records

end IMark.Long.Pulse.Sixth.Merge
