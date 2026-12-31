import IMark.Research.ComplexityDriverGame

/-!
# Bounded histories for powers of a single base

Under a convergence bound c, a true value at x ≥ c is a function of the
last c+1 lists of true division inputs. Suppose each divisor is b^(j+1)
with j ≤ E. A digit state can record a c+1 history at each quotient
n / b^j, together with a residue and a small-index guard. For a new digit,
a backward offset at most 2c in the child becomes an offset at most c
at a parent quotient. Thus the histories close under every digit.
-/

namespace IMark.Driven.Rules

variable (R : Rules) {b E c a i j m n x y t : Nat}

/-- The agreement test at one starting heap. -/
def AtStart (c a : Nat) : Prop :=
  ∀ f g, R.Legal a f → R.Legal a g →
    ∀ m, a+c ≤ m → m < a+c+R.w → f m = g m

private theorem zero_reset (h : R.AtStart c a) :
    R.raw a (fun _ => 0) (a+c) = R.value (a+c) := by
  have hl : R.Legal a (R.raw a (fun _ => 0)) := by
    refine ⟨R.raw_follows _ _,?_⟩
    intro m _ hm
    rw [R.raw_seed _ hm]
    exact Nat.zero_le _
  have := R.positive
  exact h _ _ hl (R.true_legal a) _ (Nat.le_refl _) (by omega)

private theorem equal_updates (he : ∀ k, R.w ≤ k → k ≤ c → R.inputs (x+k) = R.inputs (y+k))
    (hi : i ≤ c) : R.raw x (fun _ => 0) (x+i) = R.raw y (fun _ => 0) (y+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hw : R.w ≤ i
    · rw [R.raw_follows x _ _ (by omega),R.raw_follows y _ _ (by omega),he i hw hi]
      have eq : R.S.map (fun s => R.raw x (fun _ => 0) (x+i-s)) =
          R.S.map (fun s => R.raw y (fun _ => 0) (y+i-s)) := by
        apply List.map_congr_left
        intro s hs
        obtain ⟨_,_⟩ := R.steps_le s hs
        rw [Nat.add_sub_assoc (by omega : s ≤ i),Nat.add_sub_assoc (by omega : s ≤ i)]
        exact ih (i-s) (by omega) (by omega)
      rw [eq]
    · rw [R.raw_seed _ (by omega : x+i < x+R.w),R.raw_seed _ (by omega : y+i < y+R.w)]

theorem recent_local (h₀ : R.AtStart c (x-c)) (h₁ : R.AtStart c (y-c))
    (hx : c ≤ x) (hy : c ≤ y)
    (he : ∀ i ≤ c-R.w, R.inputs (x-i) = R.inputs (y-i)) : R.value x = R.value y := by
  have hg : ∀ k, R.w ≤ k → k ≤ c → R.inputs (x-c+k) = R.inputs (y-c+k) := by
    intro k hk hc
    rw [show x-c+k = x-(c-k) by omega, show y-c+k = y-(c-k) by omega]
    exact he (c-k) (by omega)
  have e := R.equal_updates hg (Nat.le_refl _)
  rwa [R.zero_reset h₀,R.zero_reset h₁,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy] at e

theorem recent (h : R.PaperBound c) (hx : c ≤ x) (hy : c ≤ y)
    (he : ∀ i ≤ c-R.w, R.inputs (x-i) = R.inputs (y-i)) : R.value x = R.value y :=
  R.recent_local (h.2 _) (h.2 _) hx hy he

/-- All division ratios are positive powers of b, with exponents at most E+1. -/
def Powers (b E : Nat) : Prop := ∀ d ∈ R.D, ∃ j ≤ E, d = b^(j+1)

/-- Equality of a finite tuple of data at the two prefixes. -/
def History (b E c m n : Nat) : Prop :=
  min m (2*c+1) = min n (2*c+1) ∧ m%b^(E+1) = n%b^(E+1) ∧
  ∀ j ≤ E, ∀ i ≤ c, R.value (m/b^j-i) = R.value (n/b^j-i)

theorem history_value (h : R.History b E c m n) : R.value m = R.value n := by
  simpa using h.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _)

private theorem append_div (hb : 1 < b) (a : Fin b) (m j : Nat) :
    (b*m+a.val)/b^(j+1) = m/b^j := by
  rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt a.isLt,Nat.add_zero]

private theorem exact_behind {d : Nat} (hd : 0 < d) (ht : t ≤ x) (hx : d ∣ x-t) :
    (x-t)/d = x/d-t/d := by
  obtain ⟨q,hq⟩ := hx
  have he : x = t+d*q := by omega
  rw [hq,Nat.mul_div_cancel_left _ hd,he,Nat.add_mul_div_left _ _ hd]
  omega

private theorem same_offset {d : Nat} (he : x%d = y%d) (hx : t ≤ x) (hy : t ≤ y) :
    (x-t)%d = (y-t)%d := by
  obtain ⟨a,b,h⟩ := Nat.mod_eq_mod_iff.mp he
  exact Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩

private theorem filtered {D : List Nat} {f g : Nat → Option Nat}
    (h : ∀ d ∈ D, f d = g d) : D.filterMap f = D.filterMap g := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h d (by simp),
      ih fun i hi => h i (by simp [hi])]

private theorem child_mod (h : R.History b E c m n) (a : Fin b) :
    (b*m+a.val)%b^(E+1) = (b*n+a.val)%b^(E+1) := by
  apply Nat.add_mod_eq_add_mod_right
  rw [Nat.mul_mod,Nat.mul_mod b n,h.2.1]

theorem child_inputs (hb : 1 < b) (hd : R.Powers b E)
    (h : R.History b E c m n) (a : Fin b)
    (hm : 2*c < b*m+a.val) (hn : 2*c < b*n+a.val) (ht : t ≤ 2*c) :
    R.inputs (b*m+a.val-t) = R.inputs (b*n+a.val-t) := by
  unfold inputs divisions
  rw [List.map_filterMap,List.map_filterMap]
  apply filtered
  intro d hD
  obtain ⟨j,hj,e⟩ := hd d hD
  have hdiv : d ∣ b^(E+1) := by rw [e]; exact Nat.pow_dvd_pow _ (by omega)
  have hp := R.divs d hD
  have hpos : 0 < d := by omega
  have hm' : 0 < b*m+a.val-t := by omega
  have hn' : 0 < b*n+a.val-t := by omega
  have he : (b*m+a.val)%d = (b*n+a.val)%d := by
    rw [← Nat.mod_mod_of_dvd _ hdiv,← Nat.mod_mod_of_dvd (b*n+a.val) hdiv,R.child_mod h a]
  have hs := same_offset he (by omega : t ≤ b*m+a.val) (by omega)
  by_cases hx : d ∣ b*m+a.val-t
  · have hy : d ∣ b*n+a.val-t := Nat.dvd_iff_mod_eq_zero.mpr
      (hs.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hx))
    have hle : t/d ≤ c := by
      have := Nat.div_le_div_left (by omega : 2 ≤ d) (by decide) (a := t)
      omega
    rw [ite_eq_left ⟨hp,hm',hx⟩,ite_eq_left ⟨hp,hn',hy⟩,
      exact_behind hpos (by omega) hx,exact_behind hpos (by omega) hy]
    rw [e] at hle ⊢
    rw [append_div hb,append_div hb]
    exact congrArg some (h.2.2 j hj _ hle)
  · have hy : ¬ d ∣ b*n+a.val-t := by rwa [Nat.dvd_iff_mod_eq_zero,← hs,← Nat.dvd_iff_mod_eq_zero]
    simp [hx,hy]

/-- The tuple is closed under each digit, using the bound only for the
new top row. All lower rows are copied from the preceding state. -/
theorem history_step_local {Z : Nat} (hb : 1 < b) (hd : R.Powers b E)
    (hc : ∀ s ≤ Z, R.AtStart c s)
    (h : R.History b E c m n) (a : Fin b) :
    b*m+a.val ≤ Z → b*n+a.val ≤ Z → R.History b E c (b*m+a.val) (b*n+a.val) := by
  intro hm' hn'
  by_cases he : m = n
  · rw [he]
    exact ⟨rfl,rfl,fun _ _ _ _ => rfl⟩
  have hs := h.1
  have h₁ := Nat.le_mul_of_pos_left m (by omega : 0 < b)
  have h₂ := Nat.le_mul_of_pos_left n (by omega : 0 < b)
  have hm : 2*c < b*m+a.val := by omega
  have hn : 2*c < b*n+a.val := by omega
  refine ⟨by omega,R.child_mod h a,?_⟩
  intro j hj i hi
  cases j with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one,Nat.div_one]
    apply R.recent_local (hc _ (by omega)) (hc _ (by omega)) (by omega) (by omega)
    intro t ht
    rw [Nat.sub_sub,Nat.sub_sub]
    exact R.child_inputs hb hd h a hm hn (by omega)
  | succ j =>
    rw [append_div hb,append_div hb]
    exact h.2.2 j (by omega) i hi

theorem history_step (hb : 1 < b) (hd : R.Powers b E) (hc : R.PaperBound c)
    (h : R.History b E c m n) (a : Fin b) :
    R.History b E c (b*m+a.val) (b*n+a.val) :=
  R.history_step_local (Z := b*m+a.val+(b*n+a.val)) hb hd (fun s _ => hc.2 s) h a
    (by omega) (by omega)

end IMark.Driven.Rules
