import IMark.Research.RayBirthBook1
import IMark.Research.RayBirthBook2
import IMark.Research.RayBirthBook3
import IMark.Research.SparseTwelveInterior

/-!
# Pointwise convergence and new starts on the odd rays

The one-sided implication from a late odd mark to its parent already
characterizes failure. The forward implication uses nine affine
certificates. The converse only needs the two subtraction moves
at the heap four places before a rise.
-/

namespace IMark.Long.Rank.Phase14.Exit

open IMark.Long.Tracks IMark.Ternary RiseCheck

variable {P m x y : Nat}

instance : DecidablePred Rise := fun _ => by unfold Rise Z; infer_instance

/-- Twelve possible ratios, with bounded rounding errors. -/
theorem centre_rise (large : 9 ≤ m) (z : Z (60*m)) : NearRise (60*m) := by
  have aux {r : Nat} (q : Force r) (eq : 60*(m%9)=r) : NearRise (60*m) := by
    rw [show 60*m=540*(m/9-1)+(540+r) by omega] at z ⊢
    exact q _ z
  rcases (by omega : 60*(m%9)=0 ∨ 60*(m%9)=60 ∨ 60*(m%9)=120 ∨ 60*(m%9)=180 ∨ 60*(m%9)=240 ∨ 60*(m%9)=300 ∨ 60*(m%9)=360 ∨ 60*(m%9)=420 ∨ 60*(m%9)=480) with
    r|r|r|r|r|r|r|r|r
  · exact aux at0 r
  · exact aux at60 r
  · exact aux at120 r
  · exact aux at180 r
  · exact aux at240 r
  · exact aux at300 r
  · exact aux at360 r
  · exact aux at420 r
  · exact aux at480 r

theorem Rise.source (q : Rise y) (lo : 8 ≤ y) :
    Bad (y-8) ∨ Bad (y-5) := by
  obtain ⟨odd,z,no⟩ := q
  have ne := sub_v_ne (by decide : 0 < 4) (by omega) z
  by_cases a : Z (y-8)
  · exact .inl ⟨a,by omega⟩
  by_cases b : Z (y-5)
  · exact .inr ⟨b,by omega⟩
  have g := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (by omega) ne
    (by rwa [show y-4-4=y-8 by omega]) (by rwa [show y-4-1=y-5 by omega])
  rcases gate_cases g with ⟨d,_⟩|⟨d,e⟩
  · omega
  exact False.elim (no d e)

/-- All the conditions in the source test use actual outcomes. -/
theorem rise_iff (lo : 8 ≤ y) :
    Rise y ↔ y%10=3 ∧ (Bad (y-8) ∨ Bad (y-5)) ∧ ¬ Z (y-1) ∧
      (3 ∣ y → ¬Z (y/3)) ∧ (3 ∣ y-4 → ¬ Z ((y-4)/3)) := by
  constructor
  · intro q
    have free := (SparseWaves.RayCode14.updated (by omega) (value_eq 1 4 y)).mp q.2.1
    exact ⟨q.1,q.source lo,free.1,free.2.2.2,q.2.2⟩
  rintro ⟨odd,b,no,t,d⟩
  refine ⟨odd,(SparseWaves.RayCode14.updated (by omega) (value_eq 1 4 y)).mpr
    ⟨no,?_,fun h => by omega,t⟩,d⟩
  intro z
  rcases b with a|a
  · exact sub_v_ne (by decide : 0 < 4) (by omega) z
      (by rw [show y-4-4=y-8 by omega]; exact a.1)
  exact sub_u_ne (by decide : 0 < 1) (by omega) z
    (by rw [show y-4-1=y-5 by omega]; exact a.1)

theorem Clear.rise_bound (h : Clear P) (q : Rise y) : y ≤ P+8 := by
  by_cases small : y < 8
  · omega
  apply Nat.le_of_not_gt
  intro gt
  rcases q.source (by omega) with b|b <;> exact h _ (by omega) b

theorem slope_range {s : Nat} (mem : s ∈ slopes) :
    3 ≤ s ∧ s ≤ 72 ∧ lowerSlack s ≤ 1026 ∧ upperSlack s ≤ 774 := by
  simp [slopes] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem rise_interior (pw : Pointwise 1 4) : Interior Rise := by
  have h : IMark.GrowthScale.Interior 3 (fun m => value 1 4 (60*m) = 0) :=
    Train.sixty_interior (Or.inl ⟨rfl,rfl⟩) pw
  apply h.rational (N := 9) (D := 4320) (E := 1026) (by decide)
  intro m lo z
  obtain ⟨y,q,_,_,s,mem,a,b⟩ := centre_rise lo z
  have := slope_range mem
  rw [←Nat.mul_assoc] at a b
  exact ⟨s*60,18,y,by omega,by omega,by omega,by omega,q,by omega,by omega⟩

theorem pointwise_iff_rise :
    Pointwise 1 4 ↔ ∀ N, ∃ y, N ≤ y ∧ Rise y := by
  refine ⟨fun pw => Train.visits_late (rise_interior pw),?_⟩
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨P,h⟩ := failure_iff_last.mp fail
  obtain ⟨y,lo,q⟩ := all (P+9)
  have := h.clear.rise_bound q
  omega

theorem pointwise_iff_rise_interior : Pointwise 1 4 ↔ Interior Rise :=
  ⟨rise_interior,fun i => pointwise_iff_rise.mpr (Train.visits_late i)⟩

/-- Eventual downward inheritance alone is sufficient. -/
theorem failure_iff_inherits : ¬Pointwise 1 4 ↔
    ∃ N, ∀ y, N ≤ y → y%10=3 → Z y → 3 ∣ y-4 ∧ Z ((y-4)/3) := by
  constructor
  · intro fail
    obtain ⟨P,h⟩ := failure_iff_last.mp fail
    refine ⟨P+9,?_⟩
    intro y lo odd z
    apply Classical.byContradiction
    intro no
    have := h.clear.rise_bound (y := y) ⟨odd,z,fun d e => no ⟨d,e⟩⟩
    omega
  rintro ⟨N,q⟩ pw
  obtain ⟨y,lo,r,z,no⟩ := pointwise_iff_rise.mp pw N
  exact no (q y lo r z).1 (q y lo r z).2

end IMark.Long.Rank.Phase14.Exit
