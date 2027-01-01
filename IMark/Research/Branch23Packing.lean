import IMark.Research.Branch23Code
import IMark.Research.RayActual23

/-!
# Distinct codes survive in every later window

The general statement applies to any finite list of sampled indices.
A hypothetical finite catalogue for the real game must represent every
one of their codes. Doubling and tripling leave each code unchanged,
so matching a right neighbour in place of a left one costs no labels.
-/

namespace IMark.Long.Branch23

open SparseWaves.RayCode23

variable {A q N : Nat} {S P : Nat → Prop} {Q T : List Nat}

theorem Hit.label (h : Hit q) (hq : 0 < q) (lo : A ≤ q)
    (catalog : Represents S (value 2 3)) : ∃ r, S r ∧ code A r = code A q := by
  obtain ⟨⟨m,c⟩,b,w⟩ := catalog
  obtain ⟨t,up,_,z,same⟩ := h.window hq lo (N := b+q+1) (by omega)
  have ev : events S (180*t) ∨ events S (90*t) := by
    rcases z with l|r
    · have left := (four _ (by omega : (180*t-1)%5 = 4)).mp ((w _ (by omega)).mp l)
      rw [show 180*t-1+1 = 180*t by omega,c.family.left_pure (by omega)] at left
      exact .inl left
    · have right := (one _ (by omega : (180*t+1)%5 = 1)).mp ((w _ (by omega)).mp r)
      have left := right.2
      rw [show (180*t+1-1)/2 = 90*t by omega,c.family.left_pure (by omega)] at left
      exact .inr left
  rcases ev with ⟨r,s,j,e⟩|⟨r,s,j,e⟩
  · rw [Nat.mul_left_comm] at e
    refine ⟨r,s,?_⟩
    rw [← code_power A j r,show 3^j*r = 2*t by omega,code_two,same]
  · rw [Nat.mul_left_comm] at e
    refine ⟨r,s,?_⟩
    rw [← code_power A j r,show 3^j*r = t by omega,same]

/-- The order of the samples is retained. -/
def Matches (A : Nat) (Q : List Nat) (P : Nat → Prop) :=
  ∃ T : List Nat, T.map (code A) = Q.map (code A) ∧ ∀ t ∈ T, P t

theorem collect (h : ∀ q ∈ Q, ∃ t, P t ∧ code A t = code A q) : Matches A Q P := by
  induction Q with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons q Q ih =>
    obtain ⟨t,p,eq⟩ := h q (by simp)
    obtain ⟨T,e,z⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨t::T,by simp [eq,e],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact p
    exact z _ hr

theorem Matches.distinct (h : Matches A Q P) (uniq : (Q.map (code A)).Nodup) :
    ∃ T : List Nat, T.length = Q.length ∧ T.Nodup ∧ (T.map (code A)).Nodup ∧
      ∀ t ∈ T, P t := by
  obtain ⟨T,e,z⟩ := h
  have unique : (T.map (code A)).Nodup := by rwa [e]
  exact ⟨T,by simpa using congrArg List.length e,unique.of_map _ (fun a b h e => h (congrArg _ e)),unique,z⟩

theorem Matches.count (h : Matches A Q P) (uniq : (Q.map (code A)).Nodup)
    (contains : ∀ t, P t → t ∈ T) : Q.length ≤ T.length := by
  obtain ⟨U,e,z,_,m⟩ := h.distinct uniq
  rw [← e]
  exact z.length_le_of_subset (fun {t} ht => contains t (m t ht))

theorem windows (samples : ∀ q ∈ Q, 0 < q ∧ A ≤ q ∧ q ≤ N ∧ Hit q) :
    Matches A Q (fun t => N ≤ t ∧ t < 36*N ∧ Hit t) := by
  apply collect
  intro q hq
  obtain ⟨pos,lo,hi,z⟩ := samples q hq
  obtain ⟨t,a,b,w,c⟩ := z.window pos lo hi
  exact ⟨t,⟨a,b,w⟩,c⟩

theorem labels (samples : ∀ q ∈ Q, 0 < q ∧ A ≤ q ∧ Hit q)
    (catalog : Represents S (value 2 3)) : Matches A Q S := by
  apply collect
  intro q hq
  obtain ⟨pos,lo,z⟩ := samples q hq
  exact z.label pos lo catalog

/-- An unbounded number of distinguishable simultaneous samples rules
out every finite catalogue, hence gives pointwise convergence. -/
theorem pointwise_of_packing
    (h : ∀ k, ∃ (A : Nat) (Q : List Nat), k < Q.length ∧ (Q.map (code A)).Nodup ∧
      ∀ q ∈ Q, 0 < q ∧ A ≤ q ∧ Hit q) : Rank.Pointwise 2 3 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨S,c,_⟩ := actual_iff.mp no
  obtain ⟨m,b⟩ := c.1
  obtain ⟨A,Q,large,uniq,z⟩ := h (m+1)
  have le := (labels z c).count (T := List.range (m+1)) uniq
    (fun t p => List.mem_range.mpr (Nat.lt_succ_of_le (b.bound t p)))
  simp only [List.length_range] at le
  omega

end IMark.Long.Branch23
