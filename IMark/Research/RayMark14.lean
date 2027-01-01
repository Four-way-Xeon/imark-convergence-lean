import IMark.Research.RayMark14Data
import IMark.Research.RayMark14Proof1
import IMark.Research.RayMark14Proof2
import IMark.Research.RayMark14Proof3
import IMark.Research.RayMark14Proof4

/-!
# A linear estimate from one persistent odd mark

At every possible last losing centre L the affine certificates force
a losing heap x congruent to 3 modulo 10 with 3*x+1 > 2*L and with
at most one factor of three in x+2. Its primitive label exceeds 2*L/45.
-/

namespace IMark.Long.FirstEvent14.Mark

open Check SparseWaves.RayCode14

private structure Case where
  d : Nat
  r : Nat
  proof : Reject d r

private def casesList : List Case := [
  ⟨30,0,at30x0⟩,
  ⟨30,20,at30x20⟩,
  ⟨90,5,at90x5⟩,
  ⟨90,10,at90x10⟩,
  ⟨90,45,at90x45⟩,
  ⟨90,75,at90x75⟩,
  ⟨180,15,at180x15⟩,
  ⟨180,25,at180x25⟩,
  ⟨180,35,at180x35⟩,
  ⟨180,40,at180x40⟩,
  ⟨180,65,at180x65⟩,
  ⟨180,85,at180x85⟩,
  ⟨180,105,at180x105⟩,
  ⟨180,125,at180x125⟩,
  ⟨180,130,at180x130⟩,
  ⟨180,145,at180x145⟩,
  ⟨180,155,at180x155⟩,
  ⟨360,115,at360x115⟩,
  ⟨360,235,at360x235⟩,
  ⟨1080,55,at1080x55⟩,
  ⟨1080,70,at1080x70⟩,
  ⟨1080,175,at1080x175⟩,
  ⟨1080,250,at1080x250⟩,
  ⟨1080,295,at1080x295⟩,
  ⟨1080,340,at1080x340⟩,
  ⟨1080,355,at1080x355⟩,
  ⟨1080,415,at1080x415⟩,
  ⟨1080,430,at1080x430⟩,
  ⟨1080,535,at1080x535⟩,
  ⟨1080,610,at1080x610⟩,
  ⟨1080,655,at1080x655⟩,
  ⟨1080,700,at1080x700⟩,
  ⟨1080,715,at1080x715⟩,
  ⟨1080,775,at1080x775⟩,
  ⟨1080,790,at1080x790⟩,
  ⟨1080,880,at1080x880⟩,
  ⟨1080,895,at1080x895⟩,
  ⟨1080,970,at1080x970⟩,
  ⟨1080,1015,at1080x1015⟩,
  ⟨1080,1060,at1080x1060⟩,
  ⟨1080,1075,at1080x1075⟩,
  ⟨2160,160,at2160x160⟩,
  ⟨2160,520,at2160x520⟩,
  ⟨2160,1240,at2160x1240⟩,
  ⟨2160,1600,at2160x1600⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem complete :
    ∀ y ∈ List.range 2160, 5 ∣ y →
      ∃ c ∈ casesList, 0 < c.d ∧ c.d ∣ 2160 ∧ c.d ≤ 2160 ∧ y%c.d = c.r := by decide +kernel

variable {L : Nat} {S : Nat → Prop}

theorem found (h : Sparse.LastFive 1 4 L) : Found L := by
  have allowed := h.1
  have lo := lower h
  obtain ⟨c,_,pos,d,le,e⟩ := complete (L%2160) (List.mem_range.mpr (by omega)) (by omega)
  rw [Nat.mod_mod_of_dvd _ d] at e
  exact c.proof.apply pos (by omega) e h

theorem permanent (h : Sparse.LastFive 1 4 L) :
    ∃ x, 2*L < 3*x+1 ∧ ¬ 45 ∣ x+2 ∧ ∀ j, Hit (3^j*(x+2)-2) := by
  obtain ⟨x,t,d,p⟩ := found h
  exact ⟨x,t,d,p.ray h t⟩

theorem large_label (h : Sparse.LastFive 1 4 L) (p : Represents S (value 1 4)) :
    ∃ r, S r ∧ 2*L < 45*r := by
  obtain ⟨x,t,d,z⟩ := found h
  obtain ⟨r,q,_,v⟩ := z.member h t d p
  exact ⟨r,q,v⟩

theorem label_bound {m : Nat} (h : Sparse.LastFive 1 4 L)
    (p : Represents S (value 1 4)) (cap : ∀ r, S r → r ≤ m) : L < (45*m+1)/2 := by
  obtain ⟨r,a,b⟩ := large_label h p
  have := cap _ a
  omega

end IMark.Long.FirstEvent14.Mark
