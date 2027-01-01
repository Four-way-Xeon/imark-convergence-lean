import IMark.Research.PulseSevenCriterion

/-!
# A decision problem on the 85 incoming bits

Promise n = 340 modulo 432. The first 51 choices inspect the half
window and the next 34 inspect the third window. A mask records a
set of positions where a negative instance looks like a positive one.
-/

namespace IMark.Long.Pulse.Sixth.Seven

open ResidueHits Sparse

namespace Probe
variable {n m i j k x y : Nat} {xs : List Nat} {p : Window}

def pos (n i : Nat) := if i<51 then 3*n-27+i else 2*n-18+(i-51)
def answer (n i : Nat) : Bool := decide (value 2 3 (pos n i)=0)
def pattern (i : Nat) := if i<51 then half.testBit i else third.testBit (i-51)

theorem positive (r : Run 2 n 7 true) (hi : i<85) : answer n i=pattern i := by
  have e := seven23_residue r
  obtain ⟨p,q⟩ := windows r
  apply Bool.eq_iff_iff.mpr
  unfold answer pos pattern
  rw [decide_eq_true_eq]
  split
  · have z := p i (by dsimp only;omega)
    simp only [anchor] at z
    rw [show 3*n-27=6*(n-9)/2 by omega]
    exact z.symm
  have z := q (i-51) (by dsimp only;omega)
  simp only [anchor] at z
  rw [show 2*n-18=6*(n-9)/3 by omega]
  exact z.symm

theorem four_reads (e : n%432=340) :
    Run 2 n 7 true ↔ (answer n 69 && answer n 82 && answer n 19 && answer n 41)=true := by
  rw [criterion, and_iff_right e]
  simp only [answer,pos,show ¬ 69<51 by decide,show ¬ 82<51 by decide,
    show 19<51 by decide,show 41<51 by decide,ite_true,ite_false,
    Bool.and_eq_true,decide_eq_true_eq,Four]
  rw [show 2*n-18+(69-51)=2*n by omega,show 2*n-18+(82-51)=2*n+13 by omega,
    show 3*n-27+19=3*n-8 by omega,show 3*n-27+41=3*n+14 by omega]
  simp only [and_assoc]

def FalseMatch (x : Nat) :=
  ∃ n, n%432=340 ∧ ¬ Run 2 n 7 true ∧
    ∀ i, i<85 → x.testBit i=true → answer n i=pattern i

private def seen (p : Window) (n i : Nat) :=
  decide (p.start≤pos n i ∧ pos n i<p.start+p.size) &&
    (p.bits.testBit (pos n i-p.start) == pattern i)

/-- A differing answer at the designated index is checked explicitly. -/
def Valid (n x j : Nat) (ls : List Line) :=
  let col := fun i : Nat => get ls (if i<51 then 0 else 1)
  n%432=340 ∧ checked 2 3 ls=true ∧
    (∀ i ∈ List.range 85, x.testBit i=true → seen (col i) n i=true) ∧
    j<85 ∧ (col j).start≤pos n j ∧ pos n j<(col j).start+(col j).size ∧
    (col j).bits.testBit (pos n j-(col j).start) ≠ pattern j

instance (n x j : Nat) (ls : List Line) : Decidable (Valid n x j ls) := by
  unfold Valid; infer_instance

private theorem read (h : Known 2 3 p) (lo : p.start≤pos n i) (up : pos n i<p.start+p.size) :
    answer n i=p.bits.testBit (pos n i-p.start) := by
  have eq := h (pos n i-p.start) (by omega)
  rw [Nat.add_sub_cancel' lo] at eq
  exact Bool.eq_iff_iff.mpr (by rw [answer,decide_eq_true_eq,eq])

theorem negative (n j : Nat) (ls : List Line) (ok : Valid n x j ls) : FalseMatch x := by
  obtain ⟨e,h,a,b,c,d,f⟩ := ok
  have known := checked_sound (by decide) (by decide) h
  refine ⟨n,e,fun r => f ?_,fun i hi z => ?_⟩
  · exact (read (known _) c d).symm.trans (positive r b)
  have t := a i (List.mem_range.mpr hi) z
  simp only [seen,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  exact (read (known _) t.1.1 t.1.2).trans t.2

def Sub (x y : Nat) := x &&& y = x

instance (x y : Nat) : Decidable (Sub x y) := by unfold Sub;infer_instance

theorem sub_bit (e : Sub x y) (h : x.testBit i=true) : y.testBit i=true := by
  have t := congrArg (fun z => z.testBit i) e
  simpa only [Nat.testBit_and,h,Bool.true_and] using t

def Cover (gs masks : List Nat) :=
  (∀ i ∈ List.range 85, ∃ g ∈ gs, g.testBit i=true) ∧
  ∀ a ∈ gs, ∀ b ∈ gs, ∀ c ∈ gs, ∃ x ∈ masks, Sub (a ||| b ||| c) x

instance (gs masks : List Nat) : Decidable (Cover gs masks) := by
  unfold Cover;infer_instance

theorem avoid {gs masks : List Nat} (cover : Cover gs masks)
    (ok : ∀ x ∈ masks, FalseMatch x) (hi : i<85) (hj : j<85) (hk : k<85) :
    ∃ n, n%432=340 ∧ ¬ Run 2 n 7 true ∧
      answer n i=pattern i ∧ answer n j=pattern j ∧ answer n k=pattern k := by
  obtain ⟨a,ha,p⟩ := cover.1 i (List.mem_range.mpr hi)
  obtain ⟨b,hb,q⟩ := cover.1 j (List.mem_range.mpr hj)
  obtain ⟨c,hc,r⟩ := cover.1 k (List.mem_range.mpr hk)
  obtain ⟨x,mem,e⟩ := cover.2 a ha b hb c hc
  obtain ⟨n,rem,neg,same⟩ := ok x mem
  exact ⟨n,rem,neg,same _ hi (sub_bit e (by simp [Nat.testBit_or,p])),
    same _ hj (sub_bit e (by simp [Nat.testBit_or,q])),
    same _ hk (sub_bit e (by simp [Nat.testBit_or,r]))⟩

end Probe

end IMark.Long.Pulse.Sixth.Seven
