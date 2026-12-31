import IMark.Research.Transfer14FrontCommon

/-!
# Removing shifts at the same scale

An extra zero costs one mismatch with the period-five reference word.
If the number of mismatches in each sufficiently late interval [n,3n)
is bounded by c, the option of moving 30 places to the right can occur
at most c times in a row. The shift preserves the residue and therefore
the score. Its contribution to the transport error is bounded explicitly.

We also turn the mismatch hypothesis into a bounded list of extra zeros
on each interval [n,Mn), with no lower threshold on n.
-/

namespace IMark.Long.Front.Config

open Density PhaseDensity

variable {g : Config} {b c x i k : Nat}

private theorem unit (h : g.Extra x) : mismatch g.u g.v x = 1 := by
  unfold mismatch
  exact ite_eq_right (fun he => h.1 (he.mp h.2))

private theorem cap (g : Config) (n k : Nat) :
    total (mismatch g.u g.v) n k ≤ k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [total]
    have hm : mismatch g.u g.v n ≤ 1 := by unfold mismatch; split <;> omega
    have := ih (n+1)
    omega

private theorem shorter (f : Nat → Nat) (a : Nat) {m n : Nat} (h : m ≤ n) :
    total f a m ≤ total f a n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [total_add]
  exact Nat.le_add_right _ _

private theorem many_intervals (h : Rare (mismatch g.u g.v) b c) (n M : Nat) :
    total (mismatch g.u g.v) n (M*n) ≤ M*(b+c) := by
  induction M with
  | zero => simp [total]
  | succ M ih =>
    rw [Nat.succ_mul M n,total_add,Nat.succ_mul M]
    apply Nat.add_le_add ih
    by_cases hl : b ≤ n+M*n
    · have h₁ := shorter (mismatch g.u g.v) (n+M*n) (by omega : n ≤ 2*(n+M*n))
      have h₂ := h _ hl
      omega
    have := cap g (n+M*n) n
    omega

theorem select (g : Config) (n k : Nat) :
    ∃ L : List Nat, L.length ≤ total (mismatch g.u g.v) n k ∧
      ∀ x, x ∈ L ↔ n ≤ x ∧ x < n+k ∧ g.Extra x := by
  induction k generalizing n with
  | zero =>
    refine ⟨[],Nat.zero_le _,?_⟩
    intro x
    simp only [List.not_mem_nil, Nat.add_zero, false_iff]
    omega
  | succ k ih =>
    obtain ⟨L,hl,he⟩ := ih (n+1)
    rw [total]
    by_cases hx : g.Extra n
    · refine ⟨n::L,by rw [List.length_cons,unit hx]; omega,?_⟩
      intro x
      rw [List.mem_cons,he]
      by_cases hn : x = n
      · subst x
        simp [hx]
      rw [or_iff_right hn,show n+1+k=n+(k+1) by omega,
        show n+1 ≤ x ↔ n ≤ x by omega]
    · refine ⟨L,by omega,?_⟩
      intro x
      rw [he]
      by_cases hn : x = n
      · subst x
        simp [hx]
      rw [show n+1+k=n+(k+1) by omega,show n+1 ≤ x ↔ n ≤ x by omega]

/-- A uniform list size for every fixed multiplicative span. -/
theorem sparse (h : Rare (mismatch g.u g.v) b c) (M : Nat) :
    ∃ K, ∀ n : Nat, 0 < n →
      ∃ L : List Nat, L.length ≤ K ∧ ∀ x, x ∈ L ↔ n ≤ x ∧ x < M*n ∧ g.Extra x := by
  refine ⟨M*(b+c),?_⟩
  intro n _
  obtain ⟨L,hl,he⟩ := select g n (M*n-n)
  have hs := shorter (mismatch g.u g.v) n (Nat.sub_le (M*n) n)
  refine ⟨L,Nat.le_trans hl (Nat.le_trans hs (many_intervals (g := g) h n M)),?_⟩
  intro x
  rw [he]
  by_cases hn : n ≤ x
  · rw [show x < n+(M*n-n) ↔ x < M*n by omega]
  · simp [hn]

private theorem cost (h : ∀ j, j < k → g.Extra (x+30*j)) :
    k ≤ total (mismatch g.u g.v) x (30*k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := unit (h k (by omega))
    rw [Nat.mul_succ,total_add]
    have h₃ : total (mismatch g.u g.v) (x+30*k) 30 =
        mismatch g.u g.v (x+30*k) + total (mismatch g.u g.v) (x+30*k+1) 29 := rfl
    rw [h₃,h₂]
    omega

private theorem last (h : Rare (mismatch g.u g.v) b c)
    (hx : b+30*(c+1) ≤ x) (hv : g.Valid x i) :
    ∃ d, d ≤ c ∧ g.Valid (x+30*d) i ∧ ¬g.Extra (x+30*d+30) := by
  apply Classical.byContradiction
  intro no
  have all (j : Nat) (hj : j ≤ c) : g.Valid (x+30*j) i := by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      have h₀ := ih (by omega)
      have h₁ : g.Extra (x+30*j+30) := Classical.byContradiction fun he =>
        no ⟨j,by omega,h₀,he⟩
      refine ⟨by rwa [Nat.mul_succ,← Nat.add_assoc],hv.2.1,?_⟩
      rw [show (x+30*(j+1))%30 = x%30 by omega]
      exact hv.2.2
  have h₁ := cost (g := g) (x := x) (k := c+1) (fun j hj => (all j (by omega)).1)
  have h₂ := shorter (mismatch g.u g.v) x (show 30*(c+1) ≤ 2*x by omega)
  have h₃ := h x (by omega)
  omega

private theorem transport {d : Nat} (hi : i ≤ 7) (hd : d ≤ c)
    (h : g.Next (x+30*d) i 2000000) :
    g.Next x i (2000000+729*(128*(30*c))) := by
  obtain ⟨y,v,w,hv,hw,hs,hl,hr⟩ := h
  rw [show (x+30*d)%30 = x%30 by omega] at hs
  have lo : 3^w ≤ 729 := Nat.pow_le_pow_right (by decide) hw
  have up : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide) hi
  have he := Nat.mul_le_mul lo (Nat.mul_le_mul up (Nat.mul_le_mul_left 30 hd))
  rw [Nat.mul_add (2^i),Nat.mul_add (3^w)] at hl hr
  exact ⟨y,v,w,hv,hw,hs,by omega,by omega⟩

/-- Every same-residue chain stops in the controlled interval, so the
single-step certificate yields a genuine advance with bounded error. -/
theorem advance (h : Rare (mismatch g.u g.v) b c) (hj : g.Jump) :
    ∃ B C, g.Steps B C := by
  refine ⟨54000+b+30*(c+1),2000000+729*(128*(30*c)),?_⟩
  intro x i hx hv
  obtain ⟨d,hd,hdv,hstop⟩ := last h (by omega) hv
  exact transport hv.2.1 hd ((hj _ _ (by omega) hdv).resolve_left hstop)

end IMark.Long.Front.Config
