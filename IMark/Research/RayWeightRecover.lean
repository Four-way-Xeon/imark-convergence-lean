import IMark.Research.RaySequential
import IMark.Research.RayWeightTruncate

/-!
# Recovering the actual outcome by a sequential finite-state machine

For any two positive subtraction steps u < v, a mask containing every
losing heap and excluding every division into a losing heap determines
the actual outcome. At most v preceding outcome bits are needed. The
mask may be wrong on a finite prefix. A weight observation separating
zero and one always supplies such a mask.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Complexity GrowthBad Tracks RayAutomatic

variable {u v b A n : Nat} {P : Nat → Prop} {F f : Nat → Nat}

private theorem prop_small : Sequential.Small Prop := by
  classical
  refine ⟨2,fun p => ⟨if p then 1 else 0,by split <;> omega⟩,?_⟩
  intro p q e
  have h := congrArg Fin.val e
  apply propext
  by_cases hp : p <;> by_cases hq : q <;> simp_all

private def memory (u v n : Nat) (i : Fin v) : Prop :=
  i.val < n ∧ value u v (n-(i.val+1)) = 0

private theorem past {k : Nat} (hk : 0 < k) (le : k ≤ v) :
    memory u v n ⟨k-1,by omega⟩ ↔ k ≤ n ∧ value u v (n-k)=0 := by
  simp only [memory,Nat.sub_add_cancel hk]
  exact and_congr_left' (by omega)

private def result (hu : 0 < u) (hv : u < v) (p : Prop) (s : Fin v → Prop) :=
  p ∧ ¬s ⟨u-1,by omega⟩ ∧ ¬s ⟨v-1,by omega⟩

private def advance (hu : 0 < u) (hv : u < v) (p : Prop) (s : Fin v → Prop)
    (i : Fin v) := if i.val=0 then result hu hv p s else s ⟨i.val-1,by omega⟩

/-- Abstract mask recovery. Any information at unblocked winning heaps
may be discarded. The machine needs the mask only on a tail. -/
theorem recover (hu : 0 < u) (hv : u < v) (auto : Readable b P)
    (yes : ∀ n, A ≤ n → value u v n = 0 → P n)
    (safe : ∀ n, A ≤ n → P n → 0 ∉ divValues u v n) :
    Automatic b (labels u v) := by
  let Q (n : Nat) := if A+v ≤ n then P n else value u v n=0
  have input : Readable b Q := auto.tail (A+v) (by intro n hn; simp [Q,hn])
  have law (n : Nat) : value u v n=0 ↔ result hu hv (Q n) (memory u v n) := by
    unfold result
    rw [past hu (by omega : u ≤ v),past (by omega : 0 < v) (Nat.le_refl _)]
    constructor
    · intro z
      refine ⟨?_,fun h => sub_u_ne hu h.1 z h.2,fun h => sub_v_ne (by omega) h.1 z h.2⟩
      unfold Q
      split
      · exact yes n (by omega) z
      exact z
    rintro ⟨hit,left,right⟩
    unfold Q at hit
    split at hit
    · exact (real_zero_iff hu hv (by omega)).mpr
        ⟨fun z => right ⟨by omega,z⟩,fun z => left ⟨by omega,z⟩,safe n (by omega) hit⟩
    exact hit
  have update (n : Nat) : memory u v (n+1) = advance hu hv (Q n) (memory u v n) := by
    funext i
    unfold advance
    split
    · rename_i eq
      simp only [memory,eq,Nat.zero_lt_succ,true_and,Nat.zero_add,Nat.add_sub_cancel]
      exact propext (law n)
    rename_i ne
    simp only [memory]
    rw [show n+1-(i.val+1)=n-(i.val-1+1) by omega]
    exact propext (and_congr_left' (by omega))
  have real : Readable b (fun n => value u v n=0) := by
    apply Sequential.observe input ((Sequential.fin v).arrow prop_small)
      (memory u v) (advance hu hv) update
    intro x y same eq
    rw [law,law,propext same,eq]
  apply real.machine
  intro x y e
  unfold labels
  by_cases z : value u v x=0
  · simp [z,e.mp z]
  simp [z,mt e.mpr z]

/-- A move to a losing quotient forces exactly unit weight. This uses
no restriction on the sum u+v. -/
theorem unit_of_gate (hu : 0 < u) (hv : u < v) (lo : v ≤ n)
    (gate : 0 ∈ divValues u v n) : weight u v n=1 := by
  have nz : value u v n ≠ 0 := fun z => ((real_zero_iff hu hv lo).mp z).2.2 gate
  rw [weight_eq nz]
  rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
  · rw [half_exact d]
    have := weight_pos (u := u) (v := v) (n := n/2)
    omega
  rw [third_exact d]
  have := weight_pos (u := u) (v := v) (n := n/3)
  omega

/-- Any tag which separates the weights zero and one suffices, even
if the machine is only required to make this distinction eventually. -/
theorem labels_of_separator (hu : 0 < u) (hv : u < v) (aut : Automatic b F)
    (test : Nat → Prop)
    (zero : ∀ n, A ≤ n → weight u v n=0 → test (F n))
    (one : ∀ n, A ≤ n → weight u v n=1 → ¬ test (F n)) :
    Automatic b (labels u v) := by
  apply recover hu hv (A := A+v) (Readable.from_machine aut test)
  · intro n hn z
    have := weight_pos (u := u) (v := v) (n := n)
    exact zero n (by omega) (by omega)
  intro n hn hit gate
  exact one n (by omega) (unit_of_gate hu hv (by omega) gate) hit

theorem labels_of_colour (hu : 0 < u) (hv : u < v) (sep : f 0 ≠ f 1)
    (aut : Automatic b (fun n => f (weight u v n))) :
    Automatic b (labels u v) := by
  refine labels_of_separator hu hv aut (· = f 0) (A := 0) ?_ ?_
  · intro n _ z
    rw [z]
  intro n _ e
  rw [e]
  exact Ne.symm sep

end IMark.Long.OffsetGrid.WeightPrefix
