import IMark.Research.PulseSevenProof

/-!
# Exact recognition of all maximal loss runs of length seven

The four probes are genuine heaps of the same game. They determine
both full division windows as well as the seven top-row samples.
-/

namespace IMark.Long.Pulse.Sixth.Seven

open ResidueHits Sparse

variable {n k a b w x : Nat}

/-- Starting point for the two quotient windows and their merge. -/
def anchor (n : Nat) := 6*(n-9)

def Four (n : Nat) : Prop :=
  value 2 3 (2*n)=0 ∧ value 2 3 (2*n+13)=0 ∧
  value 2 3 (3*n-8)=0 ∧ value 2 3 (3*n+14)=0

def Windows (n : Nat) : Prop :=
  Known 2 3 ⟨anchor n / 2,51,half⟩ ∧ Known 2 3 ⟨anchor n / 3,34,third⟩

private theorem at_seven (k : Nat) : Matches k seven ↔ Run 2 (432*k+340) 7 true := by
  unfold Matches seven Run
  simp only [List.forall_mem_map,List.mem_range,valAt,LaneGrid.Check.truth,game,
    ite_true,Point.atIndex,Loss,iff_true]
  constructor <;> intro h i hi <;> specialize h i hi <;>
    rw [show 2592*k+(2045+6*i)=6*(432*k+340+i)+5 by omega] at * <;> exact h

private theorem at_probes (k : Nat) : Matches k probes ↔ Four (432*k+340) := by
  unfold Matches probes Four
  simp only [List.forall_mem_cons,valAt,LaneGrid.Check.truth,game,ite_true,Point.atIndex]
  rw [show 2*(432*k+340)=864*k+680 by omega,
    show 864*k+680+13=864*k+693 by omega,
    show 3*(432*k+340)-8=1296*k+1012 by omega,
    show 3*(432*k+340)+14=1296*k+1034 by omega]
  simp

private theorem at_band : Matches k (band a b w x) →
    Known 2 3 ⟨a*k+b,w,x⟩ := by
  intro h i hi
  have l := h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  change x.testBit i=true ↔ value 2 3 (a*k+b+i)=0
  rw [Nat.add_assoc]
  change (if x.testBit i then value 2 3 (a*k+(b+i))=0
    else value 2 3 (a*k+(b+i)) ≠ 0) at l
  cases e : x.testBit i <;> simp [e] at l ⊢ <;> exact l

theorem windows (r : Run 2 n 7 true) : Windows n := by
  have e := seven23_residue r
  obtain ⟨k,rfl⟩ : ∃ k, n=432*k+340 := ⟨n/432,by omega⟩
  have h := forceWords k ((at_seven k).mpr r)
  unfold Windows anchor
  rw [show 6*(432*k+340-9)/2=1296*k+993 by omega,
    show 6*(432*k+340-9)/3=864*k+662 by omega]
  exact ⟨at_band (fun _ m => h _ (List.mem_append_left _ m)),
    at_band (fun _ m => h _ (List.mem_append_right _ m))⟩

theorem four (h : Windows n) (e : n%432=340) : Four n := by
  have a := (h.2 18 (by dsimp only;decide)).mp (by dsimp only;decide)
  have b := (h.2 31 (by dsimp only;decide)).mp (by dsimp only;decide)
  have c := (h.1 19 (by dsimp only;decide)).mp (by dsimp only;decide)
  have d := (h.1 41 (by dsimp only;decide)).mp (by dsimp only;decide)
  simp only [anchor] at a b c d
  unfold Four
  rw [show 2*n=6*(n-9)/3+18 by omega,show 6*(n-9)/3+18+13=6*(n-9)/3+31 by omega,
    show 3*n-8=6*(n-9)/2+19 by omega,show 3*n+14=6*(n-9)/2+41 by omega]
  exact ⟨a,b,c,d⟩

theorem criterion (n : Nat) : Run 2 n 7 true ↔ n%432=340 ∧ Four n := by
  constructor
  · exact fun h => ⟨seven23_residue h, four (windows h) (seven23_residue h)⟩
  rintro ⟨e,h⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=432*k+340 := ⟨n/432,by omega⟩
  exact (at_seven k).mp (forceSeven k ((at_probes k).mpr h))

theorem windows_iff (n : Nat) : Run 2 n 7 true ↔ n%432=340 ∧ Windows n :=
  ⟨fun r => ⟨seven23_residue r,windows r⟩,fun h => (criterion n).mpr ⟨h.1,four h.2 h.1⟩⟩

def gates := expand 102 half third

theorem forced (r : Run 2 n 7 true) : Gates 2 3 (anchor n) 102 gates := by
  have e := seven23_residue r
  obtain ⟨p,q⟩ := windows r
  have h := incoming (a:=anchor n) (n:=102) (by unfold anchor;omega)
    (by unfold anchor;omega) p q
    (by simp only [covers,decide_eq_true_eq];unfold anchor;omega)
    (by simp only [covers,decide_eq_true_eq];unfold anchor;omega)
  simpa only [signals,align,Nat.sub_self,Nat.shiftRight_zero,gates] using h

end IMark.Long.Pulse.Sixth.Seven
