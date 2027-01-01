import IMark.Research.GrowthBadDigit
import IMark.Research.RayAutomatic
import IMark.Research.OffsetGrid

/-!
# Automaticity of every truncated projection weight

A fixed threshold test for the weight uses only finitely many shifted
and divided outcome tests. Combining the first K threshold tests makes
the entire word n ↦ min (W n) K automatic, even when W is unbounded.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open GrowthBad GrowthBad.Readable Complexity RayAutomatic

variable {u v b K : Nat} {F : Nat → Nat} {P : Nat → Nat → Prop}

/-- No convergence or growth assumption is needed. -/
theorem threshold (aut : Automatic b (labels u v)) (k : Nat) :
    Readable b (fun n => weight u v n ≤ k) := by
  have zero : Readable b (fun n => value u v n = 0) :=
    (from_machine aut (· = 0)).congr (fun n => (labels_zero u v n).symm)
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      apply zero.congr
      intro n
      have e := weight_pos (u := u) (v := v) (n := n)
      omega
    | succ k =>
      have h₂ (i : Nat) := (((residue (b := b) (by decide : 0 < 2) i).and (constant (i ≤ k))).and
        (((ih ((k-i)/2) (by omega)).divide (by decide : 0 < 2)).back (5*i)))
      have h₃ (i : Nat) := ((((residue (b := b) (by decide : 0 < 3) i).times
        (by decide : 0 < 2)).and (constant (i ≤ k))).and
        (((ih ((k-i)/3) (by omega)).divide (by decide : 0 < 3)).back (5*i)))
      apply (zero.or (((h₂ 0).or (h₂ 1)).or (((h₃ 0).or (h₃ 1)).or (h₃ 2)))).congr
      intro n
      by_cases z : value u v n = 0
      · have e := weight_pos (u := u) (v := v) (n := n)
        omega
      rw [weight_eq z,half,third]
      rcases (show n%2=0 ∨ n%2=1 by omega) with e|e <;>
        rcases (show (2*n)%3=0 ∨ (2*n)%3=1 ∨ (2*n)%3=2 by omega) with d|d|d <;>
        rw [e,d] <;> omega

private theorem product (read : ∀ k, Readable b (P k)) (K : Nat) :
    ∃ N, ∃ tag : Nat → Fin N,
      (∀ x y, tag x = tag y → ∀ k, k < K → (P k x ↔ P k y)) ∧
      (∀ x y, tag x = tag y → ∀ d, d < b → tag (b*x+d) = tag (b*y+d)) := by
  induction K with
  | zero => exact ⟨1,fun _ => 0,by intros;omega,by intros;rfl⟩
  | succ k ih =>
    obtain ⟨M,left,out₁,step₁⟩ := ih
    obtain ⟨N,right,out₂,step₂⟩ := read k
    let tag (x : Nat) : Fin (M*N) :=
      ⟨(left x).val + M*(right x).val,pair_lt (left x).isLt (right x).isLt⟩
    have both {x y : Nat} (eq : tag x = tag y) : left x = left y ∧ right x = right y := by
      obtain ⟨l,r⟩ := pair_unique (left x).isLt (left y).isLt (congrArg Fin.val eq)
      exact ⟨Fin.ext l,Fin.ext r⟩
    refine ⟨_,tag,?_,?_⟩
    · intro x y eq i lt
      obtain ⟨l,r⟩ := both eq
      by_cases last : i=k
      · subst i; exact out₂ r
      exact out₁ x y l i (by omega)
    intro x y eq d hd
    obtain ⟨l,r⟩ := both eq
    unfold tag
    rw [step₁ x y l d hd,step₂ r d hd]

/-- A finite collection of readable tests can decode a finite-valued
word without a fixed choice of numeric coding for that collection. -/
theorem automatic_of_tests (read : ∀ k, Readable b (P k))
    (out : ∀ x y, (∀ i, i < K → (P i x ↔ P i y)) → F x = F y) : Automatic b F := by
  classical
  obtain ⟨N,tag,same,step⟩ := product read K
  let rep (s : Fin N) := if h : ∃ n, tag n = s then Classical.choose h else 0
  have eq (n : Nat) : tag n = tag (rep (tag n)) := by
    have hit : ∃ t, tag t = tag n := ⟨n,rfl⟩
    unfold rep
    rw [dite_eq_left hit]
    exact (Classical.choose_spec hit).symm
  exact ⟨N,⟨tag,fun s d => tag (b*rep s+d.val),fun s => F (rep s),
    fun n _ d => step _ _ (eq n) d.val d.isLt,fun n _ => out _ _ (same _ _ (eq n))⟩⟩

theorem truncated (aut : Automatic b (labels u v)) (K : Nat) :
    Automatic b (fun n => min (weight u v n) K) := by
  apply automatic_of_tests (K := K) (threshold aut)
  intro x y agree
  by_cases l : weight u v x < K
  · have r := (agree _ l).mp (Nat.le_refl _)
    have := (agree _ (by omega : weight u v y < K)).mpr (Nat.le_refl _)
    omega
  by_cases r : weight u v y < K
  · have := (agree _ r).mpr (Nat.le_refl _)
    omega
  omega

theorem restore (aut : Automatic b (labels u v)) (cap : ∀ n, weight u v n ≤ K) :
    Automatic b (weight u v) := by
  have same : (fun n => min (weight u v n) K) = weight u v :=
    funext fun n => Nat.min_eq_left (cap n)
  exact same ▸ truncated aut K

end IMark.Long.OffsetGrid.WeightPrefix
