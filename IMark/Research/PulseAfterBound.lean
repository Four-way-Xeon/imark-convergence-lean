import IMark.Research.PulseAfterArithmetic
import IMark.Research.PulseAfterProof1
import IMark.Research.PulseAfterProof2
import IMark.Research.PulseAfterProof3
import IMark.Research.PulseAfterProof4

/-!
# Two nearby permanent rays and a linear lower bound on a label

If a last losing multiple L of five exists, two losing heaps at
residue 9 modulo 10 lie strictly between L and 3L at most 160 apart.
Their ternary rays persist from this first interval onwards and cannot
represent the same primitive label. At least one label exceeds L/90.
All conclusions concerning L are conditional on its existence.
-/

namespace IMark.Long.Pulse.After

open Check
open SparseWaves.RayCode23

private structure Case where
  d : Nat
  r : Nat
  proof : Reject d r

private def casesList : List Case := [
  ⟨30,0,at30x0⟩,
  ⟨30,20,at30x20⟩,
  ⟨120,5,at120x5⟩,
  ⟨360,15,at360x15⟩,
  ⟨360,25,at360x25⟩,
  ⟨360,35,at360x35⟩,
  ⟨360,40,at360x40⟩,
  ⟨360,45,at360x45⟩,
  ⟨360,55,at360x55⟩,
  ⟨360,65,at360x65⟩,
  ⟨360,70,at360x70⟩,
  ⟨360,75,at360x75⟩,
  ⟨360,85,at360x85⟩,
  ⟨360,95,at360x95⟩,
  ⟨360,100,at360x100⟩,
  ⟨360,105,at360x105⟩,
  ⟨360,115,at360x115⟩,
  ⟨360,135,at360x135⟩,
  ⟨360,155,at360x155⟩,
  ⟨360,160,at360x160⟩,
  ⟨360,165,at360x165⟩,
  ⟨360,175,at360x175⟩,
  ⟨360,185,at360x185⟩,
  ⟨360,190,at360x190⟩,
  ⟨360,195,at360x195⟩,
  ⟨360,205,at360x205⟩,
  ⟨360,215,at360x215⟩,
  ⟨360,220,at360x220⟩,
  ⟨360,225,at360x225⟩,
  ⟨360,235,at360x235⟩,
  ⟨360,250,at360x250⟩,
  ⟨360,255,at360x255⟩,
  ⟨360,275,at360x275⟩,
  ⟨360,280,at360x280⟩,
  ⟨360,285,at360x285⟩,
  ⟨360,295,at360x295⟩,
  ⟨360,305,at360x305⟩,
  ⟨360,310,at360x310⟩,
  ⟨360,315,at360x315⟩,
  ⟨360,325,at360x325⟩,
  ⟨360,335,at360x335⟩,
  ⟨360,340,at360x340⟩,
  ⟨360,345,at360x345⟩,
  ⟨360,355,at360x355⟩,
  ⟨2160,10,at2160x10⟩,
  ⟨2160,130,at2160x130⟩,
  ⟨2160,145,at2160x145⟩,
  ⟨2160,265,at2160x265⟩,
  ⟨2160,370,at2160x370⟩,
  ⟨2160,490,at2160x490⟩,
  ⟨2160,505,at2160x505⟩,
  ⟨2160,625,at2160x625⟩,
  ⟨2160,730,at2160x730⟩,
  ⟨2160,850,at2160x850⟩,
  ⟨2160,865,at2160x865⟩,
  ⟨2160,985,at2160x985⟩,
  ⟨2160,1090,at2160x1090⟩,
  ⟨2160,1210,at2160x1210⟩,
  ⟨2160,1225,at2160x1225⟩,
  ⟨2160,1345,at2160x1345⟩,
  ⟨2160,1450,at2160x1450⟩,
  ⟨2160,1570,at2160x1570⟩,
  ⟨2160,1585,at2160x1585⟩,
  ⟨2160,1705,at2160x1705⟩,
  ⟨2160,1810,at2160x1810⟩,
  ⟨2160,1930,at2160x1930⟩,
  ⟨2160,1945,at2160x1945⟩,
  ⟨2160,2065,at2160x2065⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem complete :
    ∀ y ∈ List.range 2160, 5 ∣ y →
      ∃ c ∈ casesList, 0 < c.d ∧ c.d ∣ 2160 ∧ c.d ≤ 2160 ∧ y%c.d = c.r := by decide +kernel

variable {L : Nat} {S : Nat → Prop}

theorem close (h : Sparse.LastFive 2 3 L) : Pair L := by
  have allowed := h.1
  have lo := lower h
  obtain ⟨c,_,pos,d,le,e⟩ := complete (L%2160) (List.mem_range.mpr (by omega)) (by omega)
  rw [Nat.mod_mod_of_dvd _ d] at e
  exact c.proof.apply pos (by omega) e h

theorem permanent (h : Sparse.LastFive 2 3 L) :
    ∃ x y, L < x ∧ x < y ∧ y < 3*L ∧ y ≤ x+160 ∧
      ∀ j, Hit (3^j*(x+1)-1) ∧ Hit (3^j*(y+1)-1) := by
  obtain ⟨x,y,a,b,c,d,hx,hy⟩ := close h
  have e := clear_of_last h
  exact ⟨x,y,a,b,c,d,fun j => ⟨ray e a hx j,ray e (by omega) hy j⟩⟩

theorem distinct_labels (h : Sparse.LastFive 2 3 L) (p : Represents S (value 2 3)) :
    ∃ r s, S r ∧ S s ∧ r ≠ s ∧ (L < 90*r ∨ L < 90*s) := by
  obtain ⟨r,s,_,_,a,b,c,_,_,_,_,large⟩ := (close h).spectrum (clear_of_last h) p
  exact ⟨r,s,a,b,c,large⟩

theorem large_label (h : Sparse.LastFive 2 3 L) (p : Represents S (value 2 3)) :
    ∃ r, S r ∧ L < 90*r := by
  obtain ⟨r,s,a,b,_,large⟩ := distinct_labels h p
  exact large.elim (fun lo => ⟨r,a,lo⟩) (fun lo => ⟨s,b,lo⟩)

theorem label_bound {m : Nat} (h : Sparse.LastFive 2 3 L) (p : Represents S (value 2 3))
    (cap : ∀ r, S r → r ≤ m) : L < 90*m := by
  obtain ⟨r,hr,lo⟩ := large_label h p
  have := cap r hr
  omega

end IMark.Long.Pulse.After
