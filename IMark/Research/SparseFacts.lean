import IMark.Research.SparseFlip

/-!
# Small numerical facts from certified zero windows

A value is one precisely when it is nonzero and no option has value
one. A single option of value one already excludes that value. We use
this asymmetry to prove a few extra division facts near a long witness.
-/

namespace IMark.Long.Sparse.Facts

/-- One of two facts about a single numerical value. -/
def Fact (u v x j : Nat) (b : Bool) : Prop :=
  if b then value u v x = j else value u v x ≠ j

def Away (u v x j d : Nat) : Prop :=
  d ∣ x → value u v (x/d) ≠ j

def Gate (u v x j : Nat) (b : Bool) : Prop :=
  if b then j ∈ divValues u v x else j ∉ divValues u v x

theorem cut (u v a n x : Nat) (p : Window) (hp : Known u v p)
    (hc : (decide (p.start ≤ a ∧ a+n ≤ p.start+p.size) &&
      ((p.bits >>> (a-p.start)) % 2^n == x)) = true) :
    Known u v ⟨a,n,x⟩ := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  intro i hi
  change i < n at hi
  change x.testBit i = true ↔ value u v (a+i) = 0
  rw [← hc.2,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp only [hi,decide_true,Bool.true_and]
  rw [hp _ (by omega), show p.start+(a-p.start+i) = a+i by omega]

theorem read (u v x : Nat) (b : Bool) (p : Window) (hp : Known u v p)
    (hc : (decide (p.start ≤ x ∧ x < p.start+p.size) &&
      (p.bits.testBit (x-p.start) == b)) = true) : Fact u v x 0 b := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  have e := hp (x-p.start) (by omega)
  rw [hc.2,Nat.add_sub_of_le hc.1.1] at e
  cases b <;> simp_all [Fact]

theorem skip (u v x j d : Nat) (h : decide (¬ d ∣ x) = true) : Away u v x j d :=
  fun hd => False.elim ((of_decide_eq_true h) hd)

theorem away (u v x j d : Nat) (h : Fact u v (x/d) j false) : Away u v x j d :=
  fun _ => h

theorem closed (u v x j : Nat) (h₂ : Away u v x j 2) (h₃ : Away u v x j 3) :
    Gate u v x j false := by
  intro h
  obtain ⟨q,hq,hv⟩ := List.mem_map.mp h
  obtain ⟨d,hd,_,_,ht,rfl⟩ := mem_divisions.mp hq
  simp at hd
  rcases hd with rfl|rfl
  · exact h₂ ht hv
  · exact h₃ ht hv

theorem openGate (u v x j d : Nat)
    (hc : decide ((d = 2 ∨ d = 3) ∧ 0 < x ∧ d ∣ x) = true)
    (h : Fact u v (x/d) j true) : Gate u v x j true := by
  obtain ⟨hd,hx,he⟩ := of_decide_eq_true hc
  exact List.mem_map.mpr ⟨x/d,mem_divisions.mpr
    ⟨d,by simpa using hd,by omega,hx,he,rfl⟩,h⟩

theorem positive (u v x j : Nat)
    (hc : decide (0 < u ∧ u < v ∧ v ≤ x) = true)
    (lo : j = 0 ∨ (j = 1 ∧ Fact u v x 0 false))
    (hu : Fact u v (x-u) j false) (hv : Fact u v (x-v) j false)
    (hd : Gate u v x j false) : Fact u v x j true := by
  obtain ⟨hp,hk,he⟩ := of_decide_eq_true hc
  have le : value u v x ≤ j := by
    apply Nat.le_of_not_lt
    intro ht
    rw [real_follows hp hk 0 x (by omega)] at ht
    have hy := mem_of_lt_mex ht
    simp only [List.mem_cons] at hy
    rcases hy with hj|hj|hj
    · exact hv hj.symm
    · exact hu hj.symm
    · exact hd hj
  change value u v x = j
  rcases lo with h|⟨h,hx⟩
  · omega
  · change value u v x ≠ 0 at hx
    omega

theorem zero (u v x : Nat) (hc : decide (0 < u ∧ u < v ∧ v ≤ x) = true)
    (hu : Fact u v (x-u) 0 false) (hv : Fact u v (x-v) 0 false)
    (hd : Gate u v x 0 false) : Fact u v x 0 true :=
  positive u v x 0 hc (.inl rfl) hu hv hd

theorem one (u v x : Nat) (hc : decide (0 < u ∧ u < v ∧ v ≤ x) = true)
    (hn : Fact u v x 0 false) (hu : Fact u v (x-u) 1 false)
    (hv : Fact u v (x-v) 1 false) (hd : Gate u v x 1 false) : Fact u v x 1 true :=
  positive u v x 1 hc (.inr ⟨rfl,hn⟩) hu hv hd

theorem occupied (u v x : Nat) (h : Fact u v x 0 true) : Fact u v x 1 false := by
  change value u v x = 0 at h
  change value u v x ≠ 1
  omega

theorem follower (u v x j y : Nat)
    (hc : decide (0 < u ∧ u < v ∧ v ≤ x ∧
      (y = x-u ∨ y = x-v ∨ 2*y = x ∨ 3*y = x)) = true)
    (hy : Fact u v y j true) : Fact u v x j false := by
  obtain ⟨hp,hk,he,hd⟩ := of_decide_eq_true hc
  change value u v y = j at hy
  change value u v x ≠ j
  intro bad
  rw [real_follows hp hk 0 x (by omega)] at bad
  apply mex_not_mem _
  rw [bad,List.mem_cons,List.mem_cons]
  rcases hd with h|h|h|h
  · exact .inr (.inl (h ▸ hy.symm))
  · exact .inl (h ▸ hy.symm)
  · right; right
    exact openGate u v x j 2 (by apply decide_eq_true; omega)
      (by rw [show x/2 = y by omega]; exact hy)
  · right; right
    exact openGate u v x j 3 (by apply decide_eq_true; omega)
      (by rw [show x/3 = y by omega]; exact hy)

end IMark.Long.Sparse.Facts
