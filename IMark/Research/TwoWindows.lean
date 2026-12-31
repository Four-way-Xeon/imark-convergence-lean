import IMark.Research.ComplexitySegments

/-!
# Factor diversity in two short windows

Consider two positions with different letters followed by the same
L−1 letters. The length-L factors crossing one of those two positions
include at least L+1 distinct words. No observation outside these two
short neighbourhoods is needed. The argument applies to any binary word.
-/

namespace IMark.Long.TwoWindows

open MultipleDensity (SameBlock)

variable {P U : Nat → Prop} {L x y a b : Nat}

/-- A lower bound with the permitted starting positions prescribed. -/
def DiverseOn (P U : Nat → Prop) (L : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = L+1 ∧ (∀ x ∈ xs, U x) ∧
    xs.Pairwise (fun x y => ¬ SameBlock P L x y)

private theorem unique {xs : List Nat}
    (h : xs.Pairwise (fun x y => ¬ SameBlock P L x y))
    (hx : x ∈ xs) (hy : y ∈ xs) (eq : SameBlock P L x y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl|hx'
    · rcases List.mem_cons.mp hy with rfl|hy'
      · rfl
      · exact False.elim (first _ hy' eq)
    · rcases List.mem_cons.mp hy with rfl|hy'
      · exact False.elim (first _ hx' (fun i hi => (eq i hi).symm))
      · exact ih rest hx' hy'

/-- One pair can be supplied for each coordinate. The two factors
must differ there and agree strictly to its right. Earlier letters
need not agree. -/
theorem forks (nonempty : ∃ x, U x)
    (split : ∀ k, k < L → ∃ x y, U x ∧ U y ∧ ¬ (P (x+k) ↔ P (y+k)) ∧
      ∀ i, k < i → i < L → (P (x+i) ↔ P (y+i))) : DiverseOn P U L := by
  induction L generalizing P with
  | zero =>
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨[x],rfl,by simpa using hx,by simp⟩
  | succ L ih =>
    let Q (i : Nat) := P (i+1)
    have tail (u v : Nat) (h : SameBlock P (L+1) u v) : SameBlock Q L u v := by
      intro i hi
      unfold Q
      rw [Nat.add_assoc,Nat.add_assoc v]
      exact h _ (by omega)
    have shorter : DiverseOn Q U L := by
      apply ih
      intro k hk
      obtain ⟨u,v,hu,hv,ne,same⟩ := split (k+1) (by omega)
      refine ⟨u,v,hu,hv,?_,?_⟩
      · unfold Q
        rwa [Nat.add_assoc,Nat.add_assoc v]
      · intro i lo hi
        unfold Q
        rw [Nat.add_assoc,Nat.add_assoc v]
        exact same _ (by omega) (by omega)
    obtain ⟨xs,len,area,dist⟩ := shorter
    have add (u : Nat) (hu : U u) (fresh : ∀ v ∈ xs, ¬ SameBlock P (L+1) u v) :
        DiverseOn P U (L+1) := by
      refine ⟨u::xs,by simp [len],?_,List.pairwise_cons.mpr ⟨fresh,?_⟩⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hu
        · exact area _ ht
      · exact dist.imp (fun ne e => ne (tail _ _ e))
    obtain ⟨u,v,hu,hv,ne,same⟩ := split 0 (by omega)
    by_cases seen : ∃ z ∈ xs, SameBlock P (L+1) u z
    · obtain ⟨z,hz,ez⟩ := seen
      apply add v hv
      intro t ht et
      have eq : z = t := by
        apply unique dist hz ht
        intro i hi
        have uv : Q (u+i) ↔ Q (v+i) := by
          unfold Q
          rw [Nat.add_assoc,Nat.add_assoc v]
          exact same _ (by omega) (by omega)
        exact ((tail u z ez i hi).symm.trans uv).trans (tail v t et i hi)
      subst t
      exact ne ((ez 0 (by omega)).trans (et 0 (by omega)).symm)
    · exact add u hu (fun z hz e => seen ⟨z,hz,e⟩)

/-- A pair with different centre letters and a common right word. -/
def Twins (P : Nat → Prop) (a b L : Nat) : Prop :=
  ¬ (P a ↔ P b) ∧ ∀ t, 0 < t → t < L → (P (a+t) ↔ P (b+t))

/-- The allowed factors cross at least one of the two centres. -/
def Crosses (a b L x : Nat) : Prop :=
  (x ≤ a ∧ a < x+L) ∨ (x ≤ b ∧ b < x+L)

theorem Twins.diverse (h : Twins P a b L) (hl : 0 < L) (ha : L ≤ a+1) (hb : L ≤ b+1) :
    DiverseOn P (Crosses a b L) L := by
  apply forks ⟨a,.inl ⟨Nat.le_refl _,by omega⟩⟩
  intro k hk
  refine ⟨a-k,b-k,.inl ⟨by omega,by omega⟩,.inr ⟨by omega,by omega⟩,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega : k ≤ a),Nat.sub_add_cancel (by omega : k ≤ b)]
    exact h.1
  · intro i lo hi
    rw [show a-k+i = a+(i-k) by omega,show b-k+i = b+(i-k) by omega]
    exact h.2 _ (by omega) (by omega)

end IMark.Long.TwoWindows
