import IMark.Research.PulseDifferenceProof
import IMark.Research.Sparse

/-!
# A fixed lag change at every positive step

For the first game compare heaps 6*x-13 and 6*x-19. For the second
compare 6*x-7 and 6*x-19. The two outcomes differ at a fixed positive
proportion of indices x=D*n, uniformly for all positive D, including
multiples of five. No period or convergence hypothesis is needed.
The comparisons do not specify which of the two heaps is losing.
-/

namespace IMark.Long.Pulse.Difference

open ScaleChange (Rare offset)
open SmoothDrop (Seen Z)
open ShiftCover

variable {u x a D : Nat}

def cap (u : Nat) := if u = 1 then 36 else 72

private def opening (u : Nat) :=
  if u = 1 then 0x4a5294250a4a149429285290a490a5294a4a10a5
  else 0xc631862308c6118c31886230c606318c6230863

private theorem early (g : u = 1 ∨ u = 2) (lo : 4 ≤ a) (hi : a ≤ 27)
    (bits : ¬ ((opening u).testBit (6*a-offset u) = true ↔
      (opening u).testBit (6*a-19) = true)) : Change u a := by
  have start : Sparse.Known u (5-u) ⟨0,160,opening u⟩ :=
    Sparse.base_sound (by omega) (by omega) (by rcases g with rfl|rfl <;> decide +kernel)
  have loss (t : Nat) (ht : t < 160) : (opening u).testBit t = true ↔ Z u t := by
    simpa only [Nat.zero_add] using start t ht
  rw [loss _ (by unfold offset; omega),loss _ (by omega)] at bits
  exact ⟨lo,bits⟩

theorem detect (g : u = 1 ∨ u = 2) (hx : 0 < x) :
    ∃ a ∈ tests u, Change u (a*x) := by
  by_cases large : 4 ≤ x
  · obtain ⟨k,rfl⟩ : ∃ k, x = k+4 := ⟨x-4,by omega⟩
    rcases g with rfl|rfl
    · exact Check.sound (.inl rfl) k Check.firstChecked
    exact Check.sound (.inr rfl) k Check.secondChecked
  rcases g with rfl|rfl
  · by_cases one : x = 1
    · subst x
      exact ⟨4,by decide,early (.inl rfl) (by decide) (by decide) (by decide +kernel)⟩
    rcases (by omega : x = 2 ∨ x = 3) with rfl|rfl <;>
      exact ⟨2,by decide,early (.inl rfl) (by decide) (by decide) (by decide +kernel)⟩
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl|rfl|rfl <;>
    exact ⟨9,by decide,early (.inr rfl) (by decide) (by decide) (by decide +kernel)⟩

private theorem smooth (g : u = 1 ∨ u = 2) (ha : a ∈ tests u) :
    ∃ i j : Nat, a = 2^i*3^j ∧ a ≤ cap u := by
  have all : ∀ m ∈ tests u, m ≤ cap u ∧
      ∃ p ∈ [(1,0),(0,1),(2,0),(1,1),(3,0),(0,2),(2,1),(1,2),(3,1),(2,2),(1,3),(3,2)],
        m = 2^p.1*3^p.2 := by rcases g with rfl|rfl <;> decide +kernel
  obtain ⟨le,⟨i,j⟩,_,eq⟩ := all a ha
  exact ⟨i,j,eq,le⟩

theorem cover (g : u = 1 ∨ u = 2) : Cover (Change u) (cap u) := by
  intro n hn
  obtain ⟨m,hm,hit⟩ := detect g hn
  obtain ⟨i,j,rfl,le⟩ := smooth g hm
  exact ⟨i,j,le,hit⟩

theorem count_lower (g : u = 1 ∨ u = 2) (hd : 0 < D) (N : Nat) :
    (N/cap u+1)/3 ≤ count (Change u) D N :=
  (cover g).count_lower hd N

theorem change_iff (g : u = 1 ∨ u = 2) (x : Nat) :
    Change u x ↔ 4 ≤ x ∧ ¬ (Seen u x ↔ Seen u (x-u)) := by
  unfold Change Seen
  have e : 6*(x-u)-offset u = 6*x-19 := by unfold offset; omega
  rw [e]
  split <;> grind

def Sample (u n : Nat) : Prop := ¬ (Rare u n ↔ Seen u (5*n-u))

instance (u : Nat) : DecidablePred (Sample u) := fun _ => by unfold Sample; infer_instance

theorem sample_iff (g : u = 1 ∨ u = 2) (hx : 0 < x) :
    Change u (5*x) ↔ Sample u x := by
  rw [change_iff g, SmoothDrop.seen_five, and_iff_right (by omega : 4 ≤ 5*x)]
  rfl

/-- At step D through the original sample numbers, the comparison
is between the sample at 30*D*n-offset u and the heap at 30*D*n-19. -/
theorem samples (g : u = 1 ∨ u = 2) (hd : 0 < D) (N : Nat) :
    (N/cap u+1)/3 ≤ count (Sample u) D N := by
  have h := count_lower g (Nat.mul_pos (by decide : 0 < 5) hd) N
  have eq (n : Nat) : (0 < n ∧ Change u (5*D*n)) ↔ (0 < n ∧ Sample u (D*n)) := by
    by_cases hn : 0 < n
    · rw [Nat.mul_assoc, sample_iff g (Nat.mul_pos hd hn)]
    simp [hn]
  unfold count at h ⊢
  simpa only [eq] using h

end IMark.Long.Pulse.Difference
