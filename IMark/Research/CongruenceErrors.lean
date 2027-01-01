import IMark.Research.CongruenceTruth

/-!
# Tracking the smaller value at a disagreement

At a heap where two mex computations differ, the smaller output i
appears on the side with the larger output and is absent on the
other side. The shared division list cannot supply it. Hence a
subtraction follower disagrees with smaller output at most i.
The masks below propagate all four possible minima simultaneously.
-/

namespace IMark.Long.Planes

variable {w u v r s n a j i k z B K : Nat} {p b c : Row} {f : Nat → Nat}

abbrev Errors := Nat → Nat

def lowerFree (w : Nat) (p : Row) : Nat → Nat
  | 0 => full w
  | k+1 => lowerFree w p k &&& (p k).no

def anyBelow (e : Errors) : Nat → Nat
  | 0 => e 0
  | k+1 => anyBelow e k ||| e (k+1)

def nextErrors (w r s : Nat) (p d : Row) (e : Errors) : Errors := fun i =>
  let q := anyBelow e i
  lowerFree w p i &&& (d i).no &&& (rotate w r q ||| rotate w s q)

def errors (w r s : Nat) (seed : Row) : Nat → Errors
  | 0 => fun _ => full w
  | j+1 =>
    let t := rows w r s seed (j+1)
    let d := gates w (t ((j+1)/2)) (t ((j+1)/3))
    nextErrors w r s (t (j+1)) d (errors w r s seed j)

def verified (w r s : Nat) (seed : Row) (j : Nat) : Bool :=
  let e := errors w r s seed j
  (e 0 ||| e 1 ||| e 2 ||| e 3) == 0

private theorem lower_read (hw : 0 < w) (hp : Covers w u v z j p)
    (hn : j ≤ n) (hi : i < 4) (h : i ≤ value u v n) :
    Read w (lowerFree w p i) (z*n) := by
  induction i with
  | zero => exact read_full hw _
  | succ i ih =>
    exact read_and.mpr ⟨ih (by omega) (by omega),(hp _ hn i (by omega)).2 (by omega)⟩

private theorem any_read {e : Errors} (h : Read w (e k) n) (le : k ≤ i) :
    Read w (anyBelow e i) n := by
  induction i with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact h
  | succ i ih =>
    by_cases a : k = i+1
    · subst k
      exact read_or.mpr (.inr h)
    exact read_or.mpr (.inl (ih (by omega)))

private theorem mex_less {x y X Y : Nat} {ds : List Nat}
    (h : mex (x :: y :: ds) < mex (X :: Y :: ds)) :
    let z := mex (x :: y :: ds)
    z ∉ ds ∧ ((x ≠ X ∧ min x X ≤ z) ∨ (y ≠ Y ∧ min y Y ≤ z)) := by
  have no := mex_not_mem (x :: y :: ds)
  have yes := mem_of_lt_mex h
  simp only [List.mem_cons,not_or] at no yes
  dsimp only
  refine ⟨no.2.2,?_⟩
  rcases yes with e|e|e
  · left; omega
  · right; omega
  exact False.elim (no.2.2 e)

private theorem split_mex {x y X Y : Nat} {ds : List Nat}
    (bad : mex (x :: y :: ds) ≠ mex (X :: Y :: ds))
    (small : min (mex (x :: y :: ds)) (mex (X :: Y :: ds)) = i) :
    i ∉ ds ∧ ((x ≠ X ∧ min x X ≤ i) ∨ (y ≠ Y ∧ min y Y ≤ i)) := by
  rcases Nat.lt_or_gt_of_ne bad with h|h
  · rw [Nat.min_eq_left (Nat.le_of_lt h)] at small
    rw [← small]
    exact mex_less h
  rw [Nat.min_eq_right (Nat.le_of_lt h)] at small
  rw [← small]
  obtain ⟨no,lt⟩ := mex_less h
  exact ⟨no,by omega⟩

theorem error_read (cfg : Config u v w r s z) (base : Covers w u v z B p)
    (vk : B+v ≤ K) (bk : 3*B ≤ K)
    (hf : Follows u v a f) (late : a+j*K ≤ n) (bad : f n ≠ value u v n)
    (small : min (f n) (value u v n) = i) (hi : i < 4) :
    Read w (errors w r s p j i) (z*n) := by
  induction j generalizing n i with
  | zero => exact read_full cfg.width _
  | succ j ih =>
    have lt := cfg.lt
    have late' := late
    rw [Nat.succ_mul] at late'
    have lower := lower_read cfg.width (rows_cover cfg base vk bk (Nat.le_refl (j+1)))
      (n := n) (by simp only [startAt,Nat.succ_ne_zero,ite_false]; omega) hi (by omega)
    have d := gates_cover cfg
      (rows_cover cfg base vk bk (show (j+1)/2 ≤ j+1 by omega))
      (rows_cover cfg base vk bk (show (j+1)/3 ≤ j+1 by omega))
      (n := n) (by omega) (by
        have e := start_div (j := j) (.inl rfl) bk
        omega) (by
        have e := start_div (j := j) (.inr rfl) bk
        omega) hi
    rw [hf _ (by omega),real_follows cfg.pos cfg.lt a n (by omega)] at bad small
    obtain ⟨no,e⟩ := split_mex bad small
    rw [errors]
    apply read_and.mpr
    refine ⟨read_and.mpr ⟨lower,d.2 no⟩,read_or.mpr ?_⟩
    rcases e with ⟨bv,lv⟩|⟨bu,lu⟩
    · exact .inr ((read_rotate cfg.width cfg.large (Nat.mul_le_mul_left z (by omega))).mpr
        (by rw [← Nat.mul_sub_left_distrib]; exact any_read (ih (by omega) bv rfl (by omega)) lv))
    exact .inl ((read_rotate cfg.width cfg.small (Nat.mul_le_mul_left z (by omega))).mpr
      (by rw [← Nat.mul_sub_left_distrib]; exact any_read (ih (by omega) bu rfl (by omega)) lu))

private theorem limit (hf : Follows u v a f) (late : a+v ≤ n) : f n ≤ 4 := by
  let xs := f (n-v) :: f (n-u) :: divValues u v n
  have sub : List.range (f n) ⊆ xs := by
    intro i hi
    have m := List.mem_range.mp hi
    rw [hf n late] at m
    exact mem_of_lt_mex m
  have count := List.nodup_range.length_le_of_subset sub
  have size := List.length_filterMap_le
    (f := fun d => if 1 < d ∧ 0 < n ∧ d ∣ n then some (n/d) else none) (l := [2,3])
  simp only [xs,List.length_range,List.length_cons,divValues,divisions,List.length_map] at count
  simp only [List.length_cons,List.length_nil] at size
  omega

theorem full_agreement (cfg : Config u v w r s z) (base : Covers w u v z B p)
    (vk : B+v ≤ K) (bk : 3*B ≤ K)
    (hj : 0 < j) (ok : verified w r s p j = true) (hf : Follows u v a f)
    (late : a+j*K ≤ n) : f n = value u v n := by
  apply Classical.byContradiction
  intro bad
  have big := Nat.le_mul_of_pos_left K hj
  have fmax := limit hf (n := n) (by omega)
  have vmax := limit (real_follows cfg.pos cfg.lt a) (n := n) (by omega)
  let i := min (f n) (value u v n)
  have hi : i < 4 := by unfold i; omega
  have err := error_read cfg base vk bk hf late bad rfl hi
  let e := errors w r s p j
  have all : Read w (e 0 ||| e 1 ||| e 2 ||| e 3) (z*n) := by
    change Read w (e i) (z*n) at err
    rw [read_or,read_or,read_or]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with h|h|h|h <;> rw [h] at err <;> exact (by grind)
  have eq : e 0 ||| e 1 ||| e 2 ||| e 3 = 0 := beq_iff_eq.mp ok
  rw [eq] at all
  simp [Read] at all

theorem bound (cfg : Config u v w r s z) (base : Covers w u v z B p)
    (vk : B+v ≤ K) (bk : 3*B ≤ K)
    (hj : 0 < j) (ok : verified w r s p j = true) : PaperBound u v (j*K) := by
  refine ⟨Nat.le_trans (show v ≤ K by omega) (Nat.le_mul_of_pos_left _ hj),?_⟩
  intro a f g hf hg n late _
  exact (full_agreement cfg base vk bk hj ok hf.1 late).trans
    (full_agreement cfg base vk bk hj ok hg.1 late).symm

end IMark.Long.Planes
