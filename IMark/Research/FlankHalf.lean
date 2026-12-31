import IMark.Research.FlankHalfData
import IMark.Research.FlankGap

/-!
# The missing half in the two-residue test for the first game

Every pair of adjacent residues modulo five contains a zero in every
interval [A,A+c+256], conditional on a uniform convergence bound c.
This also forces zeros in at least three distinct residues. Neither
the local test nor its treatment of the opening assumes convergence.
-/

namespace IMark.Long.FlankHalf

open Tracks

private def opening (n : Nat) := n ∈ [0,2,5,7,12,17,19,22,25]

private instance (n : Nat) : Decidable (opening n) := by unfold opening; infer_instance

private theorem opening_ok (n : Nat) (hn : n ≤ 25) : value 1 4 n = 0 ↔ opening n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 4
    · have h : ∀ i : Fin 4, value 1 4 i = 0 ↔ opening i := by decide +kernel
      exact h ⟨n,small⟩
    have gate : 0 ∈ divValues 1 4 n ↔
        (2 ∣ n ∧ value 1 4 (n/2) = 0) ∨ (3 ∣ n ∧ value 1 4 (n/3) = 0) := by
      constructor
      · exact gate_cases
      · rintro (⟨hd,hz⟩|⟨hd,hz⟩)
        · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
        · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩
    have table : ∀ i : Fin 26, 4 ≤ i.val →
        (((¬opening (i.val-4)) ∧ (¬opening (i.val-1)) ∧
          ¬ ((2 ∣ i.val ∧ opening (i.val/2)) ∨ (3 ∣ i.val ∧ opening (i.val/3)))) ↔
        opening i.val) := by decide +kernel
    rw [real_zero_iff (by decide) (by decide) (by omega)]
    simp only [ne_eq,gate,ih (n-4) (by omega) (by omega),
      ih (n-1) (by omega) (by omega),ih (n/2) (by omega) (by omega),
      ih (n/3) (by omega) (by omega)]
    exact table ⟨n,by omega⟩ (by simp; omega)

private theorem early {m : Nat} (hm : m < 148) (gap : Gap m) : False := by
  have a := gap 19 (by omega) (by omega)
  have b := gap 22 (by omega) (by omega)
  have c := gap 25 (by omega) (by omega)
  have h₁ : ¬ flank 2 19 m := fun h => a h ((opening_ok _ (by decide)).mpr (by decide))
  have h₂ : ¬ flank 2 22 m := fun h => b h ((opening_ok _ (by decide)).mpr (by decide))
  have h₃ : ¬ flank 2 25 m := fun h => c h ((opening_ok _ (by decide)).mpr (by decide))
  unfold flank at *
  omega

variable {m A B c a b : Nat}

/-- A gap at offsets ±2 rules out all three ways of stopping a
guessed zero on the central track. -/
theorem quiet14 (gap : Gap m) : value 1 4 m ≠ 0 ∧ 0 ∉ divValues 1 4 m := by
  by_cases small : m < 148
  · exact (early small gap).elim
  have h := FlankGap.quiet14 (m := m) (by omega)
    (fun x lo hi e => gap x (by omega) (by omega) e)
  refine ⟨h.1,?_⟩
  intro mem
  rcases gate_cases mem with ⟨even,z⟩|⟨dv,z⟩
  · let k := (m/2-74)/72
    let i := (m/2-74)%72
    have eq : m = 144*k+(148+2*i) := by unfold k i; omega
    have hz : value 1 4 (72*k+(74+i)) = 0 := by
      rwa [show 72*k+(74+i) = m/2 by omega]
    obtain ⟨steps,ok⟩ := verified i (Nat.mod_lt _ (by decide))
    exact sound hz (eq ▸ gap) ok
  · exact h.2 dv z

/-- Every pair of adjacent residues modulo five occurs among the
zeros of every such interval, including intervals at the origin. -/
theorem pair14 (hc : PaperBound 1 4 c) (hw : A+c+256 ≤ B) (r : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ flank 2 x r ∧ value 1 4 x = 0 := by
  apply Classical.byContradiction
  intro bad
  let k := (c+1)/5
  let n := A+123+(r+5-(A+123)%5)%5
  have quiet (j : Nat) (hj : 0 < j) (hk : j ≤ k) :
      value 1 4 (n+j*5) ≠ 0 ∧ 0 ∉ divValues 1 4 (n+j*5) := by
    apply quiet14
    intro x lo hi hx hz
    refine bad ⟨x,?_,?_,?_,hz⟩
    all_goals unfold flank at *; unfold n k at *; omega
  have low : 4 ≤ c := by
    have h := track_bound (n := 4) (k := 0) (by decide) (by decide) hc
      (by decide) (by intro j hj h; omega) (by decide +kernel)
    exact h
  have cut := track_bound (n := n) (k := k) (by decide) (by decide) hc
    (by unfold n; omega) (fun j hj hk => (quiet j hj hk).2)
    (quiet k (by unfold k; omega) (Nat.le_refl _)).1
  unfold k at cut
  omega

theorem outside_two (hc : PaperBound 1 4 c) (hw : A+c+256 ≤ B) (a b : Nat) :
    ∃ x, A ≤ x ∧ x ≤ B ∧ x%5 ≠ a%5 ∧ x%5 ≠ b%5 ∧ value 1 4 x = 0 := by
  have choose : ∀ i j : Fin 5, ∃ r : Fin 5,
      ¬ flank 2 i r ∧ ¬ flank 2 j r := by unfold flank; decide +kernel
  obtain ⟨r,ha,hb⟩ := choose ⟨a%5,by omega⟩ ⟨b%5,by omega⟩
  change ¬ flank 2 (a%5) r.val at ha
  change ¬ flank 2 (b%5) r.val at hb
  obtain ⟨x,lo,hi,hx,hz⟩ := pair14 hc hw r
  refine ⟨x,lo,hi,?_,?_,hz⟩ <;> unfold flank at * <;> omega

/-- Two full progressions on the parent rows cannot have adjacent
projected residues. They would erase that pair on the common sixth. -/
theorem parents14 (hc : PaperBound 1 4 c)
    (half : Bands.Full 1 4 2 A B a) (third : Bands.Full 1 4 3 A B b)
    (hf : flank 1 a b) : B < A+6*c+1542 := by
  apply Nat.lt_of_not_ge
  intro hw
  let r := if (a+1)%5 = b%5 then a+3 else b+3
  let L := A/6+1
  obtain ⟨x,lo,hi,hx,hz⟩ := pair14 hc (A := L) (B := L+c+256) (by omega) r
  have h : (6*x)%5 = a%5 ∨ (6*x)%5 = b%5 := by
    unfold flank at *
    unfold r at hx
    split at hx <;> omega
  unfold L at lo hi
  rcases h with ha|hb
  · have z := half (6*x) (by omega) (by omega) ha (by omega)
    rw [show 6*x/2 = 3*x by omega] at z
    exact quotient_ne (.inr rfl) (by omega) z hz
  have z := third (6*x) (by omega) (by omega) hb (by omega)
  rw [show 6*x/3 = 2*x by omega] at z
  exact quotient_ne (.inl rfl) (by omega) z hz

end IMark.Long.FlankHalf
