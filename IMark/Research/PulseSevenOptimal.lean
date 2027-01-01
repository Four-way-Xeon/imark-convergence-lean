import IMark.Research.PulseSevenProbe

/-!
# Query complexity exactly four

Thirteen negative examples cover every triple of positions. The
coverage proof groups positions only to reduce the kernel work.
-/

namespace IMark.Long.Pulse.Sixth.Seven

open ResidueHits Sparse

namespace Probe

set_option maxHeartbeats 12000000 in
private def sample0 : List Line :=
  (sparse% 2 3 from 46948290 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad0 : FalseMatch 0x1fdad6ffffffffffffffe1 :=
  negative 7824724 1 sample0 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample1 : List Line :=
  (sparse% 2 3 from 66701922 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad1 : FalseMatch 0x17fdfffff890b5ffffffff :=
  negative 11116996 33 sample1 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample2 : List Line :=
  (sparse% 2 3 from 59646498 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad2 : FalseMatch 0xb7fff7fafffffff6badfa :=
  negative 9941092 0 sample2 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample3 : List Line :=
  (sparse% 2 3 from 8851074 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad3 : FalseMatch 0x18b78a10dfffe24a11fe3f :=
  negative 1475188 6 sample3 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample4 : List Line :=
  (sparse% 2 3 from 3164419266 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad4 : FalseMatch 0x1d8a4242c7ffffffffffff :=
  negative 527403220 51 sample4 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample5 : List Line :=
  (sparse% 2 3 from 19605282 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad5 : FalseMatch 0x17fdfeb7fffffb0842429a :=
  negative 3267556 0 sample5 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample6 : List Line :=
  (sparse% 2 3 from 77069922 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad6 : FalseMatch 0x17fdffffffdec24210df7d :=
  negative 12844996 1 sample6 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample7 : List Line :=
  (sparse% 2 3 from 147199074 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad7 : FalseMatch 0x1ffffffffb1092d6b5ff75 :=
  negative 24533188 1 sample7 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample8 : List Line :=
  (sparse% 2 3 from 31448130 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad8 : FalseMatch 0xb7fff6bafffffffffffe1 :=
  negative 5241364 1 sample8 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample9 : List Line :=
  (sparse% 2 3 from 37956642 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad9 : FalseMatch 0x17fdfffffdadffad6b0ac8 :=
  negative 6326116 0 sample9 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample10 : List Line :=
  (sparse% 2 3 from 1331682 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad10 : FalseMatch 0x378dfffadadeb0a10df7f :=
  negative 221956 7 sample10 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample11 : List Line :=
  (sparse% 2 3 from 28863906 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad11 : FalseMatch 0xb7fffffad8435ffffffff :=
  negative 4810660 33 sample11 (by decide +kernel)

set_option maxHeartbeats 12000000 in
private def sample12 : List Line :=
  (sparse% 2 3 from 3301602 length 102 seeds 0,0).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem bad12 : FalseMatch 0x17fdfeb7fdadff887faf75 :=
  negative 550276 1 sample12 (by decide +kernel)

private def masks : List Nat := [
  0x1fdad6ffffffffffffffe1,
  0x17fdfffff890b5ffffffff,
  0xb7fff7fafffffff6badfa,
  0x18b78a10dfffe24a11fe3f,
  0x1d8a4242c7ffffffffffff,
  0x17fdfeb7fffffb0842429a,
  0x17fdffffffdec24210df7d,
  0x1ffffffffb1092d6b5ff75,
  0xb7fff6bafffffffffffe1,
  0x17fdfffffdadffad6b0ac8,
  0x378dfffadadeb0a10df7f,
  0xb7fffffad8435ffffffff,
  0x17fdfeb7fdadff887faf75]

private def groups : List Nat := [
  0x2008080200800001a,
  0x108e25,
  0x1084042000010d6a57140,
  0x5214a0080,
  0x52dca00000000,
  0x2520000000000,
  0x1090801058000000000000,
  0x24014a520000000000000,
  0x20090800000000000000,
  0x5200000000000000000,
  0x802000000000000000000,
  0x400000000000000000000]

private theorem counterexamples : ∀ x ∈ masks, FalseMatch x := by
  simp only [masks,List.forall_mem_cons]
  exact ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11,bad12,by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem triple_cover : Cover groups masks := by decide +kernel

theorem three_match (i j k : Fin 85) :
    ∃ n, n%432=340 ∧ ¬ Run 2 n 7 true ∧
      answer n i=pattern i ∧ answer n j=pattern j ∧ answer n k=pattern k :=
  avoid triple_cover counterexamples i.isLt j.isLt k.isLt

/-- The second and third positions may depend arbitrarily on earlier answers.
A procedure stopping early can repeat a query and ignore its answer. -/
theorem three_impossible (i : Fin 85) (j : Bool → Fin 85) (k : Bool → Bool → Fin 85)
    (vote : Bool → Bool → Bool → Bool) :
    ¬ ∀ n, n%432=340 →
      let a := answer n i
      let b := answer n (j a)
      Run 2 n 7 true ↔ vote a b (answer n (k a b))=true := by
  intro correct
  let u := j (pattern i)
  let v := k (pattern i) (pattern u)
  obtain ⟨n,modulus,neg,hi,hj,hk⟩ := three_match i u v
  have win := (correct _ (seven23_residue Examples.seven)).mp Examples.seven
  have lose := correct n modulus
  dsimp only at lose
  rw [positive Examples.seven i.isLt,positive Examples.seven u.isLt,
    positive Examples.seven v.isLt] at win
  rw [hi,hj,hk] at lose
  exact neg (lose.mpr win)

end Probe

end IMark.Long.Pulse.Sixth.Seven
