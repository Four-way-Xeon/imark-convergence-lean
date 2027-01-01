import IMark.Research.PulseFortyBook1
import IMark.Research.PulseFortyBook2
import IMark.Research.PulseFortyBook3
import IMark.Research.PulseFortyBook4
import IMark.Research.PulseFortyBook5
import IMark.Research.PulseFortyBook6
import IMark.Research.PulseFortyBook7
import IMark.Research.PulseFortyBook8
import IMark.Research.PulseFortyModel
import IMark.Research.PulseFortyOpening
import IMark.Research.PulseEvenCatalog

/-!
# A loss one below a multiple of forty in every multiplicative interval

For every positive N there is an n in the half-open interval [N,6*N)
with Grundy value zero at 40*n-1. The game has subtractions 2 and 3
and exact divisions by 2 and 3. The proof does not assume convergence
or its failure. A finite failure catalogue must include a multiple of
four, strengthening the earlier exclusion of all-odd catalogues.
-/

namespace IMark.Long.Pulse.Forty

open Check
open SparseWaves.RayCode23

private structure Case where
  d : Nat
  r : Nat
  proof : Reject d r

private def casesList : List Case := [
  ⟨1080,479,sound at1080x479.impossible⟩,
  ⟨1080,159,sound at1080x159.impossible⟩,
  ⟨1080,519,sound at1080x519.impossible⟩,
  ⟨1080,879,sound at1080x879.impossible⟩,
  ⟨1080,639,sound at1080x639.impossible⟩,
  ⟨1080,999,sound at1080x999.impossible⟩,
  ⟨1080,719,sound at1080x719.impossible⟩,
  ⟨2160,1479,sound at2160x1479.impossible⟩,
  ⟨2160,759,sound at2160x759.impossible⟩,
  ⟨2160,79,sound at2160x79.impossible⟩,
  ⟨2160,1159,sound at2160x1159.impossible⟩,
  ⟨2160,439,sound at2160x439.impossible⟩,
  ⟨2160,1519,sound at2160x1519.impossible⟩,
  ⟨2160,799,sound at2160x799.impossible⟩,
  ⟨2160,1879,sound at2160x1879.impossible⟩,
  ⟨2160,119,sound at2160x119.impossible⟩,
  ⟨2160,1199,sound at2160x1199.impossible⟩,
  ⟨2160,1919,sound at2160x1919.impossible⟩,
  ⟨2160,1279,sound at2160x1279.impossible⟩,
  ⟨2160,559,sound at2160x559.impossible⟩,
  ⟨2160,1639,sound at2160x1639.impossible⟩,
  ⟨2160,1999,sound at2160x1999.impossible⟩,
  ⟨2160,239,sound at2160x239.impossible⟩,
  ⟨2160,1319,sound at2160x1319.impossible⟩,
  ⟨2160,599,sound at2160x599.impossible⟩,
  ⟨2160,1679,sound at2160x1679.impossible⟩,
  ⟨2160,279,sound at2160x279.impossible⟩,
  ⟨2160,1359,sound at2160x1359.impossible⟩,
  ⟨2160,319,sound at2160x319.impossible⟩,
  ⟨2160,1399,sound at2160x1399.impossible⟩,
  ⟨2160,679,sound at2160x679.impossible⟩,
  ⟨2160,1759,sound at2160x1759.impossible⟩,
  ⟨2160,1039,sound at2160x1039.impossible⟩,
  ⟨2160,2119,sound at2160x2119.impossible⟩,
  ⟨2160,1439,sound at2160x1439.impossible⟩,
  ⟨2160,2159,sound at2160x2159.impossible⟩,
  ⟨4320,39,sound at4320x39.impossible⟩,
  ⟨4320,2199,sound at4320x2199.impossible⟩,
  ⟨4320,1119,sound at4320x1119.impossible⟩,
  ⟨4320,399,sound at4320x399.impossible⟩,
  ⟨4320,2559,sound at4320x2559.impossible⟩,
  ⟨4320,1839,sound at4320x1839.impossible⟩,
  ⟨4320,3999,sound at4320x3999.impossible⟩,
  ⟨4320,839,sound at4320x839.impossible⟩,
  ⟨4320,2999,sound at4320x2999.impossible⟩,
  ⟨4320,199,sound at4320x199.impossible⟩,
  ⟨4320,2359,sound at4320x2359.impossible⟩,
  ⟨4320,919,sound at4320x919.impossible⟩,
  ⟨4320,3079,sound at4320x3079.impossible⟩,
  ⟨4320,959,sound at4320x959.impossible⟩,
  ⟨4320,2039,sound at4320x2039.impossible⟩,
  ⟨4320,4199,sound at4320x4199.impossible⟩,
  ⟨4320,359,sound at4320x359.impossible⟩,
  ⟨4320,3239,sound at4320x3239.impossible⟩,
  ⟨12960,3279,sound at12960x3279.impossible⟩,
  ⟨12960,7599,sound at12960x7599.impossible⟩,
  ⟨12960,11919,sound at12960x11919.impossible⟩,
  ⟨12960,3119,sound at12960x3119.impossible⟩,
  ⟨12960,7439,sound at12960x7439.impossible⟩,
  ⟨12960,11759,sound at12960x11759.impossible⟩,
  ⟨12960,2519,sound at12960x2519.impossible⟩,
  ⟨12960,6839,sound at12960x6839.impossible⟩,
  ⟨12960,11159,sound at12960x11159.impossible⟩,
  ⟨12960,1079,sound at12960x1079.impossible⟩,
  ⟨12960,5399,sound at12960x5399.impossible⟩,
  ⟨12960,9719,sound at12960x9719.impossible⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem complete :
    ∀ q ∈ List.range 324, ∃ c ∈ casesList,
      0 < c.d ∧ c.d ∣ 12960 ∧ c.d ≤ 12960 ∧ (40*q+39)%c.d = c.r := by decide +kernel

variable {d r x n : Nat} {S : Nat → Prop}

private theorem use_case (h : Reject d r) (pos : 0 < d) (lo : 64*d ≤ x)
    (rem : x%d = r) (m : Hit x) : Later x := by
  have mult := Nat.mod_add_div x d
  have div : 64 ≤ x/d := (Nat.le_div_iff_mul_le pos).mpr lo
  have eq : x = d*(x/d-64)+(64*d+r) := by
    rw [Nat.mul_sub,Nat.mul_comm d 64]
    have := Nat.mul_le_mul_left d div
    rw [Nat.mul_comm d 64] at this
    omega
  have larger := h (x/d-64) (eq ▸ m)
  rwa [← eq] at larger

theorem later (lo : 829440 ≤ x) (m : Hit x) : Later x := by
  have dv := m.2
  obtain ⟨c,_,pos,dv',le,eq⟩ := complete (x%12960/40) (List.mem_range.mpr (by omega))
  rw [show 40*(x%12960/40)+39 = x%12960 by omega,Nat.mod_mod_of_dvd _ dv'] at eq
  exact use_case c.proof pos (by omega) eq m

theorem next (lo : 20737 ≤ n) (h : Sample n) :
    ∃ m, n < m ∧ m ≤ 6*n ∧ Sample m := by
  obtain ⟨y,l,t,z,dv⟩ := later (x := 40*n-1) (by omega) ⟨h,by omega⟩
  refine ⟨(y+1)/40,by omega,by omega,?_⟩
  unfold Sample
  rwa [show 40*((y+1)/40)-1 = y by omega]

theorem interval (hn : 1 ≤ n) : ∃ m, n ≤ m ∧ m < 6*n ∧ Sample m := by
  induction n with
  | zero => omega
  | succ a ih =>
    by_cases small : a+1 ≤ 20737
    · exact Opening.cover hn small
    obtain ⟨x,l,t,z⟩ := ih (by omega)
    by_cases eq : x = a
    · obtain ⟨y,lo,hi,w⟩ := next (by omega) z
      exact ⟨y,by omega,by omega,w⟩
    exact ⟨x,by omega,by omega,z⟩

theorem frequent : Even.Frequent 4 := by
  intro N
  obtain ⟨m,l,_,z⟩ := interval (n := N+1) (by omega)
  exact ⟨40*m-1,by omega,z,.inr (by omega)⟩

theorem label (p : Represents S (value 2 3)) : ∃ r, S r ∧ 4 ∣ r :=
  (Even.catalogue p (by decide)).mp frequent

end IMark.Long.Pulse.Forty
