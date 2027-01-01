import IMark.Research.Density
import IMark.Research.RankCuts

/-!
# Three losing heaps in every interval of length fourteen or fifteen

A pile that is not losing and has no losing subtraction option must
have a losing division option. Two such requirements can conflict
when the quotients differ by one of the legal subtractions. We use
this to produce short lists of forced hits for the six residue classes
of the initial heap.
-/

namespace IMark.Long.ShortCounts

open Density Rank Tracks

variable {u v a : Nat}

/-- The one exceptional offset 3 in the first game uses the two
preceding positions. All other offsets use both subtraction options. -/
private def Hit (u v a i : Nat) : Prop :=
  1 ≤ mark u v (a+i) + mark u v (a+(i-u)) + mark u v (a+(if i < v then 1 else i-v))

private def Ready (u v a i : Nat) :=
  v ≤ i ∨ u = 1 ∧ v = 4 ∧ i = 3 ∧ (a%6 = 3 ∨ a%6 = 5)

private theorem blocked (g : Star u v) {i : Nat} (hi : Ready u v a i) (h : ¬Hit u v a i) :
    (2 ∣ a+i ∧ value u v ((a+i)/2) = 0) ∨
    (3 ∣ a+i ∧ value u v ((a+i)/3) = 0) := by
  obtain ⟨hu,hv⟩ := g.pos
  apply gate_cases
  rcases hi with hi | ⟨rfl,rfl,rfl,r⟩
  · unfold Hit at h
    rw [ite_eq_right (Nat.not_lt_of_ge hi)] at h
    apply gate_of_ne hu hv (by omega)
    · intro hz
      have := mark_iff.mpr hz
      omega
    · rw [show a+i-v = a+(i-v) by omega]
      intro hz
      have := mark_iff.mpr hz
      omega
    · rw [show a+i-u = a+(i-u) by omega]
      intro hz
      have := mark_iff.mpr hz
      omega
  · change ¬ 1 ≤ mark 1 4 (a+3) + mark 1 4 (a+2) + mark 1 4 (a+1) at h
    have off (j : Nat) (hj : j = 1 ∨ j = 2 ∨ j = 3) : value 1 4 (a+j) ≠ 0 := by
      intro hz
      have := mark_iff.mpr hz
      rcases hj with rfl|rfl|rfl <;> omega
    -- a+2 admits no division, so a−2 is forced. This rules out a−1.
    have hz : value 1 4 (a-2) = 0 := by
      apply Classical.byContradiction
      intro no
      have z := gate_dvd (gate_of_ne hu hv (by omega : 4 ≤ a+2) (off 2 (by omega))
        (by rwa [show a+2-4 = a-2 by omega]) (by rw [show a+2-1 = a+1 by omega]; exact off 1 (by omega)))
      omega
    apply gate_of_ne hu hv (by omega : 4 ≤ a+3) (off 3 (by omega))
    · rw [show a+3-4 = a-2+1 by omega]
      exact add_u_ne hu hz
    · rw [show a+3-1 = a+2 by omega]
      exact off 2 (by omega)

private def Conflict (u v x y : Nat) : Prop :=
  x+u = y ∨ x+v = y ∨ y+u = x ∨ y+v = x

private theorem conflict (g : Star u v) {x y : Nat}
    (h : Conflict u v x y) (hx : value u v x = 0) (hy : value u v y = 0) : False := by
  obtain ⟨hu,hv⟩ := g.pos
  rcases h with h|h|h|h
  · exact add_u_ne hu hx (h.symm ▸ hy)
  · exact add_v_ne (by omega) hx (h.symm ▸ hy)
  · exact add_u_ne hu hy (h.symm ▸ hx)
  · exact add_v_ne (by omega) hy (h.symm ▸ hx)

/-- j obstructs division by two at i, and k obstructs division by three.
An index may be repeated when the corresponding divisor is absent. -/
private theorem cover (g : Star u v) (a i j k : Nat)
    (hi : Ready u v a i ∧ Ready u v a j ∧ Ready u v a k)
    (h₂ : 2 ∣ a+i → ¬3 ∣ a+j ∧ Conflict u v ((a+i)/2) ((a+j)/2))
    (h₃ : 3 ∣ a+i → ¬2 ∣ a+k ∧ Conflict u v ((a+i)/3) ((a+k)/3)) :
    Hit u v a i ∨ Hit u v a j ∨ Hit u v a k := by
  apply Classical.byContradiction
  intro no
  rcases blocked g hi.1 (fun e => no (.inl e)) with ⟨hd,h⟩|⟨hd,h⟩
  · obtain ⟨off,clash⟩ := h₂ hd
    rcases blocked g hi.2.1 (fun e => no (.inr (.inl e))) with ⟨_,hy⟩|⟨hy,_⟩
    · exact conflict g clash h hy
    exact off hy
  obtain ⟨off,clash⟩ := h₃ hd
  rcases blocked g hi.2.2 (fun e => no (.inr (.inr e))) with ⟨hy,_⟩|⟨_,hy⟩
  · exact off hy
  exact conflict g clash h hy

private theorem row14_0 (a : Nat) (ha : a%6 = 0) :
    3 ≤ count 1 4 a 14 := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  have h0 := cover g a 5 5 5 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 11 11 11 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 13 13 13 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row14_1 (a : Nat) (ha : a%6 = 1) :
    3 ≤ count 1 4 a 14 := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  have h0 := cover g a 4 4 4 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 10 10 10 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 12 12 12 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row14_2 (a : Nat) (ha : a%6 = 2) :
    3 ≤ count 1 4 a 14 := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  have h0 := cover g a 4 12 7 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 5 5 5 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 9 9 9 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 10 8 13 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h4 := cover g a 10 12 13 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h5 := cover g a 11 11 11 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row14_3 (a : Nat) (ha : a%6 = 3) :
    3 ≤ count 1 4 a 14 := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  have h0 := cover g a 3 11 6 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 4 4 4 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 8 8 8 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 9 7 12 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h4 := cover g a 10 10 10 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h5 := cover g a 11 13 11 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row14_4 (a : Nat) (ha : a%6 = 4) :
    3 ≤ count 1 4 a 14 := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  have h0 := cover g a 7 7 7 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 8 6 11 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 9 9 9 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 4 12 4 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h4 := cover g a 13 13 13 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row14_5 (a : Nat) (ha : a%6 = 5) :
    3 ≤ count 1 4 a 14 := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  have h0 := cover g a 6 6 6 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 8 8 8 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 3 11 3 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 12 12 12 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h4 := cover g a 13 11 10 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row23_0 (a : Nat) (ha : a%6 = 0) :
    3 ≤ count 2 3 a 15 := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  have h0 := cover g a 5 5 5 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 7 7 7 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 4 10 4 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 11 11 11 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h4 := cover g a 13 13 13 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row23_1 (a : Nat) (ha : a%6 = 1) :
    3 ≤ count 2 3 a 15 := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  have h0 := cover g a 4 4 4 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 10 10 10 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 12 12 12 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 8 8 14 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row23_2 (a : Nat) (ha : a%6 = 2) :
    3 ≤ count 2 3 a 15 := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  have h0 := cover g a 3 3 3 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 9 9 9 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 11 11 11 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 8 14 8 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row23_3 (a : Nat) (ha : a%6 = 3) :
    3 ≤ count 2 3 a 15 := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  have h0 := cover g a 4 4 4 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 10 10 10 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 14 14 14 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row23_4 (a : Nat) (ha : a%6 = 4) :
    3 ≤ count 2 3 a 15 := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  have h0 := cover g a 3 3 3 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 9 9 9 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 13 13 13 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

private theorem row23_5 (a : Nat) (ha : a%6 = 5) :
    3 ≤ count 2 3 a 15 := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  have h0 := cover g a 6 6 6 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h1 := cover g a 8 8 8 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h2 := cover g a 5 11 5 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h3 := cover g a 12 12 12 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  have h4 := cover g a 14 14 14 (by unfold Ready; omega)
    (by unfold Conflict; omega) (by unfold Conflict; omega)
  simp only [Hit, count, total, Nat.reduceSub, Nat.reduceAdd, Nat.add_assoc,
    Nat.reduceLT, ↓reduceIte, Nat.add_zero] at *
  omega

/-- Every interval of fourteen heaps in the first game contains three zeros. -/
theorem fourteen (a : Nat) : 3 ≤ count 1 4 a 14 := by
  have h : a%6 = 0 ∨ a%6 = 1 ∨ a%6 = 2 ∨ a%6 = 3 ∨ a%6 = 4 ∨ a%6 = 5 := by omega
  rcases h with h|h|h|h|h|h
  · exact row14_0 a h
  · exact row14_1 a h
  · exact row14_2 a h
  · exact row14_3 a h
  · exact row14_4 a h
  · exact row14_5 a h

/-- The common bound, with the larger width needed by the second game. -/
theorem fifteen (g : Star u v) (a : Nat) : 3 ≤ count u v a 15 := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := fourteen a
    unfold count at *
    rw [show 15 = 14+1 by decide,total_add]
    omega
  have h : a%6 = 0 ∨ a%6 = 1 ∨ a%6 = 2 ∨ a%6 = 3 ∨ a%6 = 4 ∨ a%6 = 5 := by omega
  rcases h with h|h|h|h|h|h
  · exact row23_0 a h
  · exact row23_1 a h
  · exact row23_2 a h
  · exact row23_3 a h
  · exact row23_4 a h
  · exact row23_5 a h

end IMark.Long.ShortCounts
