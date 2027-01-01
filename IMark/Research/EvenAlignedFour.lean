import IMark.Research.EvenAlignedLow

/-!
# A uniform family with first step four

For v congruent to 4 modulo 96 the two subtractions coincide modulo
24 and 32. A backward path must meet any prescribed residue in its
lane within seven steps. For multiples of four use three such passes,
one per score. Away from multiples of three only three moves remain,
so agreement on the first three scores fixes the whole value.
-/

namespace IMark.Long.EvenAligned

open Tracks

variable {a v n L M t d r : Nat} {f g : Nat → Nat}

private theorem sweep {P : Nat → Prop} (lt : 4 < v) (row : v%96 = 4)
    (modulus : M = 24 ∨ M = 32) (small : t < M) (begin : v ≤ L)
    (stop : ∀ m, L ≤ m → m%M = t → P m)
    (step : ∀ m, L ≤ m → m%4 = t%4 → P (m-4) → P (m-v) → P m)
    (late : L+7*v ≤ n) (lane : n%4 = t%4) : P n := by
  have walk (k m : Nat) (le : L+k*v ≤ m) (res : m%M = (t+4*k)%M) : P m := by
    induction k generalizing m with
    | zero => exact stop m (by omega) (by simpa [Nat.mod_eq_of_lt small] using res)
    | succ k ih =>
      rw [Nat.succ_mul k] at le
      apply step m (by omega)
      · rcases modulus with rfl|rfl <;> omega
      · apply ih (m-4) (by omega)
        rcases modulus with rfl|rfl <;> omega
      apply ih (m-v) (by omega)
      rcases modulus with rfl|rfl <;> omega
  let k := (n+M-t)%M/4
  have h : k ≤ 7 := by unfold k; rcases modulus with rfl|rfl <;> omega
  have := Nat.mul_le_mul_right v h
  apply walk k n (by omega)
  unfold k
  rcases modulus with rfl|rfl <;> omega

private theorem option (pick : d = 2 ∨ d = 3) (pos : 0 < n) (dv : d ∣ n)
    (eq : value 4 v (n/d) = r) : r ∈ divValues 4 v n := by
  have mem : d ∈ [2,3] := by simpa using pick
  exact List.mem_map.mpr ⟨n/d,mem_divisions.mpr ⟨d,mem,by omega,pos,dv,rfl⟩,eq⟩

private theorem reset_four (lt : 4 < v) (row : v%96 = 4) (hf : Follows 4 v a f)
    (late : a+2*v ≤ n) (res : n%24 = 1 ∨ n%24 = 7 ∨ n%32 = 6) : f n = 0 := by
  have stop (m : Nat) (hm : a+v ≤ m) (hit : m%24=21 ∨ m%24=3 ∨ m%16=2) :
      f m ≠ 0 := by
    intro z
    apply ((zero_iff hf hm).mp z).2.2
    by_cases low : m%16 = 2
    · exact option (.inl rfl) (by omega) (by omega)
        ((four_odd lt (by omega) (by omega)).1 (by omega))
    exact option (.inr rfl) (by omega) (by omega)
      ((four_odd lt (by omega) (by omega)).1 (by omega))
  apply (zero_iff hf (by omega)).mpr
  refine ⟨stop _ (by omega) (by omega),stop _ (by omega) (by omega),?_⟩
  apply ((real_zero_iff (by decide : 0 < 4) lt (by omega : v ≤ n)).mp _).2.2
  rcases res with e|e|e
  · exact (four_odd lt (by omega) (by omega)).1 (by omega)
  · exact (four_odd lt (by omega) (by omega)).1 (by omega)
  exact (four_twice lt (by omega) (by omega)).1 (by omega)

private theorem lower (lt : 4 < v) (row : v%96 = 4) (hf : Follows 4 v a f)
    (hg : Follows 4 v a g) (late : a+9*v ≤ n) (nd : ¬4 ∣ n) : f n = g n := by
  have stop (m : Nat) (hm : a+2*v ≤ m) (e : m%24=1 ∨ m%24=7 ∨ m%32=6) : f m = g m :=
    (reset_four lt row hf hm e).trans (reset_four lt row hg hm e).symm
  have step (m : Nat) (hm : a+2*v ≤ m) (_ : m%4 = n%4)
      (l : f (m-4) = g (m-4)) (r : f (m-v) = g (m-v)) : f m = g m := by
    rw [hf m (by omega),hg m (by omega),l,r]
  obtain ⟨M,t,modulus,small,lane,hit⟩ :
      ∃ M t : Nat, (M=24 ∨ M=32) ∧ t < M ∧ n%4=t%4 ∧
        ∀ m, m%M=t → m%24=1 ∨ m%24=7 ∨ m%32=6 := by
    rcases (show n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h
    · exact ⟨24,1,.inl rfl,by decide,h,fun _ e => .inl e⟩
    · exact ⟨32,6,.inr rfl,by decide,h,fun _ e => .inr (.inr e)⟩
    exact ⟨24,7,.inl rfl,by decide,h,fun _ e => .inr (.inl e)⟩
  exact sweep (P := fun m => f m = g m) (L := a+2*v) lt row modulus small (by omega)
    (fun m le e => stop m le (hit m e)) (fun m le e => step m le (e.trans lane.symm))
    (by omega) lane

private theorem mex_at {xs ys : List Nat} (old : ∀ i, i < r → (mex xs=i ↔ mex ys=i))
    (mem : r ∈ xs ↔ r ∈ ys) (eq : mex xs = r) : mex ys = r := by
  by_cases low : mex ys < r
  · have := (old _ low).mpr rfl
    omega
  by_cases high : r < mex ys
  · apply False.elim
    apply mex_not_mem xs
    rw [eq]
    exact mem.mpr (mem_of_lt_mex high)
  omega

private theorem pass (lt : 4 < v) (row : v%96 = 4) (hf : Follows 4 v a f)
    (hg : Follows 4 v a g) (begin : a+v ≤ L) (small : t < 32) (lane : 4 ∣ t)
    (gate : ∀ m, m%32=t → r ∈ divValues 4 v m)
    (old : ∀ m, L ≤ m → 4 ∣ m → ∀ i, i < r → (f m=i ↔ g m=i)) :
    ∀ n, L+7*v ≤ n → 4 ∣ n → ∀ i, i < r+1 → (f n=i ↔ g n=i) := by
  intro n late four i hi
  by_cases low : i < r
  · exact old n (by omega) four i low
  rw [show i=r by omega]
  apply sweep (P := fun m => f m = r ↔ g m = r) lt row (.inr rfl) small
    (by omega : v ≤ L) _ _ late (by omega)
  · intro m le e
    rw [hf m (by omega),hg m (by omega)]
    have mem (x y : Nat) : r ∈ x :: y :: divValues 4 v m :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (gate m e))
    exact iff_of_false (fun eq => mex_not_mem _ (eq.symm ▸ mem _ _))
      (fun eq => mex_not_mem _ (eq.symm ▸ mem _ _))
  intro m le e l w
  have agree := old m le (by omega)
  rw [hf m (by omega),hg m (by omega)] at agree ⊢
  have same : r ∈ f (m-v) :: f (m-4) :: divValues 4 v m ↔
      r ∈ g (m-v) :: g (m-4) :: divValues 4 v m := by
    simp only [List.mem_cons]
    grind
  exact ⟨mex_at agree same, mex_at (fun j hj => (agree j hj).symm) same.symm⟩

private theorem top (lt : 4 < v) (row : v%96 = 4) (hf : Follows 4 v a f)
    (hg : Follows 4 v a g) (late : a+23*v ≤ n) (four : 4 ∣ n) : f n = g n := by
  have g0 (m : Nat) (e : m%32=12) : 0 ∈ divValues 4 v m :=
    option (.inl rfl) (by omega) (by omega) ((four_twice lt (by omega) (by omega)).1 (by omega))
  have g1 (m : Nat) (e : m%32=28) : 1 ∈ divValues 4 v m :=
    option (.inl rfl) (by omega) (by omega) ((four_twice lt (by omega) (by omega)).2.1 (by omega))
  have g2 (m : Nat) (e : m%32=20) : 2 ∈ divValues 4 v m :=
    option (.inl rfl) (by omega) (by omega)
      ((four_twice lt (by omega) (by omega)).2.2 (by omega) (by omega))
  have p0 := pass lt row hf hg (Nat.le_refl (a+v)) (by decide : 12 < 32)
    (by decide) g0 (by intros;omega)
  have p1 := pass lt row hf hg (by omega : a+v ≤ a+v+7*v) (by decide : 28 < 32)
    (by decide) g1 p0
  have p2 := pass lt row hf hg (by omega : a+v ≤ a+v+7*v+7*v) (by decide : 20 < 32)
    (by decide) g2 p1
  have finish (m : Nat) (le : a+22*v ≤ m) (dv : 4 ∣ m) (nd : ¬3 ∣ m) : f m = g m := by
    have cap {p : Nat → Nat} (hp : Follows 4 v a p) : p m ≤ 3 := by
      let xs := p (m-v) :: p (m-4) :: divValues 4 v m
      have sub : List.range (p m) ⊆ xs := by
        intro i h
        apply mem_of_lt_mex
        rw [← show p m = mex xs from hp m (by omega)]
        exact List.mem_range.mp h
      have bound := List.nodup_range.length_le_of_subset sub
      have pos : 0 < m := by omega
      have two : 2 ∣ m := by omega
      simpa [xs,divValues,divisions,pos,two,nd] using bound
    have := cap hf
    have := cap hg
    have agree := p2 m (by omega) dv
    have := agree 0 (by decide)
    have := agree 1 (by decide)
    have := agree 2 (by decide)
    omega
  by_cases three : 3 ∣ n
  · rw [hf _ (by omega),hg _ (by omega),finish (n-4) (by omega) (by omega) (by omega),
      finish (n-v) (by omega) (by omega) (by omega)]
  exact finish n (by omega) four three

theorem four_agree (lt : 4 < v) (row : v%96 = 4) (hf : Follows 4 v a f)
    (hg : Follows 4 v a g) (late : a+23*v ≤ n) : f n = g n := by
  by_cases four : 4 ∣ n
  · exact top lt row hf hg late four
  exact lower lt row hf hg (by omega) four

theorem four_bound (lt : 4 < v) (row : v%96 = 4) : PaperBound 4 v (23*v) :=
  ⟨by omega,fun _ _ _ hf hg _ late _ => four_agree lt row hf.1 hg.1 late⟩

end IMark.Long.EvenAligned
