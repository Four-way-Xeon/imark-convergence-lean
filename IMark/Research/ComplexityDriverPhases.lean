import IMark.Research.ComplexityDriverGame

/-!
# Permanent phase obstructions for finite subtraction sets

Suppose the subtraction residues are closed under negation modulo p
and exclude zero. On any residue with no true division-to-zero move,
a suitable legal trace remains zero at every occurrence of the residue.
Two such residues separated by a subtraction preclude synchronization.
This gives a family for any common divisor p ≥ 3 of the division rules.

At p=2 only one safe residue may be available. If all subtractions are
odd and include 1 and 3, all divisions are even, and the true outcomes
are traced from the beginning, the odd class always has nonzero game
value. This also gives a permanent discrepancy.
-/

namespace IMark.Driven.Rules

variable (R : Rules) {p r m n c s a : Nat}

/-- The subtraction residues are nonzero and closed under negation. -/
def Symmetric (p : Nat) : Prop :=
  ∀ s ∈ R.S, ¬ p ∣ s ∧ ∃ t ∈ R.S, p ∣ s+t

/-- No genuine zero is available by division on this residue from a on. -/
def Free (p r a : Nat) : Prop :=
  ∀ m, a ≤ m → m%p = r → 0 ∉ R.inputs m

/-- Seed one residue by zero and all others by one. -/
def phase (p r a : Nat) := R.raw a fun m => if m%p = r then 0 else 1

theorem phase_legal (p r : Nat) (ha : R.w ≤ a) : R.Legal a (R.phase p r a) := by
  refine ⟨R.raw_follows a _,?_⟩
  intro m hm htop
  have hs := List.length_pos_of_mem R.largest
  rw [phase,R.raw_seed _ htop,R.all_moves (by omega),List.length_append,List.length_map]
  split <;> omega

private theorem prior_ne (hs : s ≤ m) (hn : ¬ p ∣ s) (h : m%p = r) : (m-s)%p ≠ r := by
  intro he
  obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp (h.trans he.symm)
  apply hn
  rw [show s = j*p-i*p by omega]
  exact (Nat.dvd_sub_iff_left (by omega) (Nat.dvd_mul_left p i)).mpr (Nat.dvd_mul_left p j)

/-- Each subtraction predecessor is blocked by its complementary step
back to the protected class, or is a seed one. -/
theorem phase_zero (hs : R.Symmetric p) (hf : R.Free p r a)
    (hm : a ≤ m) (hr : m%p = r) : R.phase p r a m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < a+R.w
    · rw [phase,R.raw_seed _ h,ite_eq_left hr]
    have hrec : R.Follows a (R.phase p r a) := R.raw_follows _ _
    rw [hrec m (by omega),mex_eq_zero_iff]
    intro he
    rcases List.mem_append.mp he with hn | hd
    · obtain ⟨s,hsm,heq⟩ := List.mem_map.mp hn
      obtain ⟨hs',hsw⟩ := R.steps_le _ hsm
      obtain ⟨hne,t,ht,hdiv⟩ := hs _ hsm
      obtain ⟨ht',htw⟩ := R.steps_le _ ht
      by_cases hseed : m-s < a+R.w
      · rw [phase,R.raw_seed _ hseed,ite_eq_right (prior_ne (by omega) hne hr)] at heq
        contradiction
      have he : (m-s-t)%p = r := by
        obtain ⟨j,hj⟩ := hdiv
        exact Eq.trans (Nat.mod_eq_mod_iff.mpr
          ⟨j,0,by rw [Nat.zero_mul,Nat.mul_comm j p]; omega⟩) hr
      have hz := ih (m-s-t) (by omega) (by omega) he
      rw [hrec (m-s) (by omega),mex_eq_zero_iff] at heq
      exact heq (List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,hz⟩))
    · exact hf m hm hr hd

private theorem late (hp : 0 < p) (hr : r < p) (a : Nat) :
    ∃ m, a ≤ m ∧ m%p = r :=
  ⟨r+p*a,by have := Nat.le_mul_of_pos_left a hp; omega,
    by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]⟩

/-- If a bound existed, every sufficiently late occurrence of the
protected residue would be a true zero. -/
theorem forced (hs : R.Symmetric p) (hf : R.Free p r a) (ha : R.w ≤ a)
    (hc : R.PaperBound c) (hm : a+c ≤ m) (hr : m%p = r) : R.value m = 0 :=
  (R.tail hc (R.true_legal a) (R.phase_legal p r ha) hm).trans
    (R.phase_zero hs hf (by omega) hr)

theorem sub_move (hs : s ∈ R.S) (hm : s ≤ m) : m-s ∈ R.moves m := by
  apply List.mem_append_left
  exact List.mem_filterMap.mpr ⟨s,hs,ite_eq_left ⟨(R.steps_le s hs).1,hm⟩⟩

/-- Two protected residues separated by a subtraction cannot both
consist of true zeros eventually. -/
theorem no_bound_of_phases (hs : R.Symmetric p) (hr : r < p) (ha : R.w ≤ a)
    (h₁ : R.Free p r a) (hstep : s ∈ R.S) (h₂ : R.Free p ((r+s)%p) a) (c : Nat) :
    ¬ R.PaperBound c := by
  intro hc
  obtain ⟨m,hm,he⟩ := late (by omega) hr (a+c)
  have hz := R.forced hs h₁ ha hc hm he
  have he' : (m+s)%p = (r+s)%p := by rw [← Nat.mod_add_mod m p s,he]
  have ht := R.forced hs h₂ ha hc (by omega) he'
  rw [R.value_eq,mex_eq_zero_iff] at ht
  exact ht (List.mem_map.mpr ⟨_,R.sub_move hstep (by omega),by rw [Nat.add_sub_cancel,hz]⟩)

/-- A nonzero residue is free if every division rule is a multiple of p. -/
theorem free_of_common (hd : ∀ d ∈ R.D, p ∣ d) (hr : r ≠ 0) (a : Nat) :
    R.Free p r a := by
  intro m _ hm h
  obtain ⟨q,hq,_⟩ := List.mem_map.mp h
  obtain ⟨d,hD,_,_,hdv,_⟩ := mem_divisions.mp hq
  exact hr (hm.symm.trans (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (hd _ hD) hdv)))

/-- Unconditional family for arbitrary finite subtraction and division
lists. The common divisor and symmetry assumptions are finite tests. -/
theorem no_bound_common (hp : 3 ≤ p) (hs : R.Symmetric p)
    (hd : ∀ d ∈ R.D, p ∣ d) (c : Nat) : ¬ R.PaperBound c := by
  have h : ∃ r, r < p ∧ r ≠ 0 ∧ (r+R.w)%p ≠ 0 := by
    by_cases he : (1+R.w)%p = 0
    · refine ⟨2,by omega,by omega,?_⟩
      rw [show 2+R.w = 1+R.w+1 by omega,← Nat.mod_add_mod (1+R.w) p 1,he]
      simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
    · exact ⟨1,by omega,by omega,he⟩
  obtain ⟨r,hr,hn,hm⟩ := h
  exact R.no_bound_of_phases hs hr (Nat.le_refl _) (R.free_of_common hd hn _)
    R.largest (R.free_of_common hd hm _) c

private theorem empty_value : R.value 0 = 0 := by
  rw [R.value_eq,mex_eq_zero_iff]
  intro h
  obtain ⟨_,hq,_⟩ := List.mem_map.mp h
  exact Nat.not_lt_zero _ (R.smaller hq)

/-- Odd heaps are all winning. Heaps congruent to 2 modulo 4 are
losing, independently of the remaining odd subtractions or even divisors. -/
theorem odd_pattern (h₁ : 1 ∈ R.S) (h₃ : 3 ∈ R.S)
    (hs : ∀ s ∈ R.S, ¬ 2 ∣ s) (hd : ∀ d ∈ R.D, 2 ∣ d) (m : Nat) :
    (¬ 2 ∣ m → R.value m ≠ 0) ∧ (m%4 = 2 → R.value m = 0) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    constructor
    · intro ho he
      rw [R.value_eq,mex_eq_zero_iff] at he
      apply he
      apply List.mem_map.mpr
      by_cases h : m = 1
      · exact ⟨_,R.sub_move h₁ (by omega),by rw [h]; exact R.empty_value⟩
      by_cases hr : m%4 = 1
      · exact ⟨_,R.sub_move h₃ (by omega),(ih (m-3) (by omega)).2 (by omega)⟩
      · exact ⟨_,R.sub_move h₁ (by omega),(ih (m-1) (by omega)).2 (by omega)⟩
    · intro ht
      rw [R.value_eq,mex_eq_zero_iff]
      intro he
      obtain ⟨q,hq,hz⟩ := List.mem_map.mp he
      apply (ih q (R.smaller hq)).1 _ hz
      rcases List.mem_append.mp hq with hm | hm
      · obtain ⟨s,hS,he⟩ := List.mem_filterMap.mp hm
        have := hs _ hS
        split at he
        · simp only [Option.some.injEq] at he
          omega
        · contradiction
      · obtain ⟨d,hD,_,_,hdv,e⟩ := mem_divisions.mp hm
        intro he
        have hmul := Nat.mul_div_cancel' hdv
        rw [e] at hmul
        have h₄ : 4 ∣ m := hmul ▸ Nat.mul_dvd_mul (hd d hD) he
        omega

/-- In the common-factor-two case the odd residue alone suffices when
both 1 and 3 are available. The permanent trace disagrees with every
odd true position, however far the starting window is shifted. -/
theorem no_bound_odd (h₁ : 1 ∈ R.S) (h₃ : 3 ∈ R.S)
    (hs : ∀ s ∈ R.S, ¬ 2 ∣ s) (hd : ∀ d ∈ R.D, 2 ∣ d) (c : Nat) :
    ¬ R.PaperBound c := by
  intro hc
  have hsym : R.Symmetric 2 := fun s h => ⟨hs s h,s,h,by omega⟩
  obtain ⟨m,hm,he⟩ := late (by decide : 0 < 2) (by decide : 1 < 2) (R.w+c)
  exact (R.odd_pattern h₁ h₃ hs hd m).1 (by omega)
    (R.forced hsym (R.free_of_common hd (by decide : 1 ≠ 0) _) (Nat.le_refl _) hc hm he)

/-! ## Shifting a guess along a subtraction component -/

variable {g t : Nat}

private theorem plus_class (h : g ∣ s) (m : Nat) : (m+s)%g = m%g := by
  obtain ⟨u,rfl⟩ := h
  exact Nat.add_mul_mod_self_left _ _ _

private theorem minus_class (h : g ∣ s) (hm : s ≤ m) : (m-s)%g = m%g := by
  have e := plus_class h (m-s)
  rw [Nat.sub_add_cancel hm] at e
  exact e.symm

private theorem shifted (hg : ∀ s ∈ R.S, g ∣ s)
    (he : ∀ i, a+R.w ≤ i → i ≤ m → i%g = r → R.inputs i = R.inputs (i+t))
    (hn : n ≤ m) (hr : n%g = r) :
    R.raw a (fun i => R.value (i+t)) n = R.value (n+t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < a+R.w
    · exact R.raw_seed _ h
    rw [R.raw_follows _ _ n (by omega),(R.true_legal a).1 (n+t) (by omega),
      he n (by omega) hn hr]
    have eq : R.S.map (fun s => R.raw a (fun i => R.value (i+t)) (n-s)) =
        R.S.map (fun s => R.value (n+t-s)) := by
      apply List.map_congr_left
      intro s hs
      obtain ⟨_,_⟩ := R.steps_le s hs
      rw [ih (n-s) (by omega) (by omega) ((minus_class (hg _ hs) (by omega)).trans hr),
        show n-s+t = n+t-s by omega]
    rw [eq]

/-- A local quantitative obstruction. For each subtraction t, true
division inputs must change under translation by t inside every
sufficiently late window of c+1 heaps, even when restricted to the
subtraction component of the final heap. -/
theorem input_change (hg : ∀ s ∈ R.S, g ∣ s) (ht : t ∈ R.S)
    (hc : R.PaperBound c) (hm : R.w+c ≤ m) :
    ∃ i, m-c ≤ i ∧ i ≤ m ∧ i%g = m%g ∧ R.inputs i ≠ R.inputs (i+t) := by
  apply Classical.byContradiction
  intro hn
  let a := m-c-R.w
  have e : a+R.w = m-c := by unfold a; omega
  have h : ∀ i, a+R.w ≤ i → i ≤ m → i%g = m%g → R.inputs i = R.inputs (i+t) := by
    intro i hi hle hr
    exact Classical.byContradiction fun hne => hn ⟨i,by omega,hle,hr,hne⟩
  have he := R.shifted hg h (Nat.le_refl m) rfl
  have hf := R.restart (R.raw_follows a (fun i => R.value (i+t)))
  have hx := (R.tail hc (R.true_legal _) hf (m := m) (by omega)).trans he
  have hsub := R.sub_move ht (by omega : t ≤ m+t)
  rw [Nat.add_sub_cancel] at hsub
  have hmem : R.value (m+t) ∈ (R.moves (m+t)).map R.value :=
    List.mem_map.mpr ⟨m,hsub,hx⟩
  rw [R.value_eq (m+t)] at hmem
  exact mex_not_mem _ hmem

private theorem empty_inputs (hn : ∀ d ∈ R.D, ¬ d ∣ m) : R.inputs m = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨q,hq,_⟩ := List.mem_map.mp hz
  obtain ⟨d,hd,_,_,he,_⟩ := mem_divisions.mp hq
  exact hn _ hd he

/-- Every common subtraction factor must have at least one coprime
divisor rule. This allows the obstructing factors to vary with d. -/
theorem coprime_necessary (hg : ∀ s ∈ R.S, g ∣ s) (hc : R.PaperBound c) :
    ∃ d ∈ R.D, Nat.Coprime g d := by
  have hg₀ := hg R.w R.largest
  have hp : 0 < g := Nat.pos_of_dvd_of_pos hg₀ R.positive
  apply Classical.byContradiction
  intro hn
  have empty (i : Nat) (he : i%g = 1%g) : R.inputs i = [] := by
    apply R.empty_inputs
    intro d hd hdiv
    apply hn
    refine ⟨d,hd,?_⟩
    have ht := Nat.gcd_dvd_left g d
    have hq := Nat.dvd_trans (Nat.gcd_dvd_right g d) hdiv
    apply Nat.eq_one_of_dvd_one
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd 1 ht,← he,Nat.mod_mod_of_dvd i ht]
    exact Nat.dvd_iff_mod_eq_zero.mp hq
  let m := 1+g*(R.w+c)
  have hm : R.w+c ≤ m := by
    have := Nat.le_mul_of_pos_left (R.w+c) hp
    unfold m
    omega
  obtain ⟨i,_,_,he,hne⟩ := R.input_change hg R.largest hc hm
  have hr : i%g = 1%g := he.trans (Nat.add_mul_mod_self_left _ _ _)
  exact hne ((empty i hr).trans (empty _ ((plus_class hg₀ i).trans hr)).symm)

end IMark.Driven.Rules
