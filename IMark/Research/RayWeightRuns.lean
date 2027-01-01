import IMark.Research.RayWeightLevels
import IMark.Research.CascadeCount

/-!
# Long runs in every dyadic window on the finite-centre branch

Above a threshold every strict break of unit growth must occur at
2^i * 3^j * L. In [M,3M) each dyadic exponent occurs at most once.
It follows that every sufficiently late [M,2M] contains a full run
whose length along the progression is of order M / log M.
-/

namespace IMark.Long.OffsetGrid.LastCenter

open Rank

variable {u v L M n k i j t x y : Nat}

def Drop (u v n : Nat) := 5 ∣ n ∧ weight u v n < weight u v (n-5)+1

instance (u v n : Nat) : Decidable (Drop u v n) := by unfold Drop; infer_instance

def breaks (u v M : Nat) :=
  (List.range (3*M)).filter fun n => decide (M ≤ n ∧ Drop u v n)

theorem mem_breaks : n ∈ breaks u v M ↔ M ≤ n ∧ n < 3*M ∧ Drop u v n := by
  simp [breaks,and_left_comm]

private theorem at_product (h : LastCenter u v L) (g : Star u v)
    (e : 2^i*(3^j*L)+t*5 = n) (o : Optimal u v n i j L t)
    (d : Drop u v n) : t = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    have up := factor_cost g.pos.1 g.pos.2 (by unfold Star at g; omega) h.zero
      (Factor.one.two.pow i) (n := n-5) (t := t) (k := j) (by
        simp only [Nat.mul_one]
        omega)
    simp only [Nat.mul_one] at up
    have := d.2
    have := o.cost
    omega

theorem drops_at_products (h : LastCenter u v L) (g : Star u v) :
    ∃ N, ∀ n, N ≤ n → Drop u v n → ∃ i j, n = 2^i*(3^j*L) := by
  obtain ⟨N,root⟩ := h.eventually_last g
  refine ⟨N,?_⟩
  intro n hn d
  obtain ⟨i,j,m,t,o⟩ := exists_optimal g d.1
  have e := root n hn d.1 i j m t o
  subst m
  have := h.at_product g o.position o d
  exact ⟨i,j,by simpa only [this,Nat.zero_mul,Nat.add_zero] using o.position.symm⟩

private theorem one_per_index {a b : Nat} (le : a < b)
    (lo : M ≤ 2^i*(3^a*L)) (hi : 2^i*(3^b*L) < 3*M) : False := by
  have scale := Nat.pow_le_pow_right (by decide : 0 < 3) (show a+1 ≤ b by omega)
  have big := Nat.mul_le_mul_left (2^i) (Nat.mul_le_mul_right L scale)
  rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm (2^i) 3] at big
  omega

theorem upper (h : LastCenter u v L) (g : Star u v) :
    ∃ N, ∀ M k, N ≤ M → M ≤ 2^k → (breaks u v M).length ≤ k := by
  obtain ⟨N,must⟩ := h.drops_at_products g
  refine ⟨N,?_⟩
  intro M k late cap
  let l := breaks u v M
  have choose (n) : ∃ i, n ∈ l → i < k ∧ ∃ j, n = 2^i*(3^j*L) := by
    by_cases mem : n ∈ l
    · obtain ⟨lo,hi,d⟩ := mem_breaks.mp mem
      obtain ⟨i,j,e⟩ := must n (by omega) d
      have lsize := h.size
      have mass := Nat.le_mul_of_pos_left L (Nat.pow_pos (n := j) (by decide : 0 < 3))
      have big := Nat.mul_le_mul_left (2^i) (show 3 ≤ 3^j*L by omega)
      have lt : 2^i < 2^k := by omega
      exact ⟨i,fun _ => ⟨(Nat.pow_lt_pow_iff_right (by decide)).mp lt,j,e⟩⟩
    exact ⟨0,fun m => (mem m).elim⟩
  obtain ⟨f,good⟩ := Classical.skolem.mp choose
  have distinct : (l.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp
      (List.nodup_range.filter _ : l.Nodup))
    intro x y mx my ne eq
    obtain ⟨a,ea⟩ := (good x mx).2
    obtain ⟨b,eb⟩ := (good y my).2
    rw [eq] at ea
    have ⟨lx,rx,_⟩ := mem_breaks.mp mx
    have ⟨ly,ry,_⟩ := mem_breaks.mp my
    rcases Nat.lt_trichotomy a b with lt|same|gt
    · exact one_per_index lt (by rwa [ea] at lx) (by rwa [eb] at ry)
    · rw [same] at ea
      exact ne (ea.trans eb.symm)
    exact one_per_index gt (by rwa [eb] at ly) (by rwa [ea] at rx)
  have sub : l.map f ⊆ List.range k := by
    intro i mem
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (good n m).1
  simpa [l] using distinct.length_le_of_subset sub

def Run (u v n t : Nat) := ∀ a, a ≤ t → weight u v (n+5*a) = weight u v n+a

private theorem no_drop (g : Star u v) (hd : 5 ∣ n)
    (clean : ∀ x, n < x → x ≤ n+5*t → ¬Drop u v x) : Run u v n t := by
  intro a ha
  induction a with
  | zero => simp
  | succ a ih =>
    have e := ih (by omega)
    have up := increase g (n := n+5*a) (Or.inl (by omega)) 1
    have lower := clean (n+5*(a+1)) (by omega) (by omega)
    unfold Drop at lower
    rw [show n+5*(a+1)-5=n+5*a by omega] at lower
    rw [show n+5*a+1*5=n+5*(a+1) by omega] at up
    omega

/-- A run has t+1 positions including both endpoints. -/
theorem long_run (h : LastCenter u v L) (g : Star u v) :
    ∃ N, ∀ M k t, N ≤ M → M ≤ 2^k → 5*t*(k+1)+5 ≤ M →
      ∃ n, M ≤ n ∧ n+5*t ≤ 2*M ∧ 5 ∣ n ∧ Run u v n t := by
  obtain ⟨N,high⟩ := h.upper g
  refine ⟨N,?_⟩
  intro M k t late cap room
  let a := M+(5-M%5)%5
  let start := fun i : Nat => a+5*t*i
  have inside (i : Nat) (hi : i < k+1) :
      M ≤ start i ∧ start i+5*t ≤ 2*M ∧ 5 ∣ start i := by
    have lo := Nat.mul_le_mul_left (5*t) (show i+1 ≤ k+1 by omega)
    rw [Nat.mul_succ] at lo
    unfold start a
    rw [Nat.mul_assoc 5 t i] at lo ⊢
    omega
  apply Classical.byContradiction
  intro no
  have count : k+1 ≤ (breaks u v M).length := by
    apply Cascade.Change.charge (P := fun i x => start i < x ∧ x ≤ start i+5*t)
    · intro i hi
      obtain ⟨lo,up,d⟩ := inside i hi
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨start i,lo,up,d,no_drop g d ?_⟩
      intro x one two br
      exact miss ⟨x,mem_breaks.mpr ⟨by omega,by omega,br⟩,one,two⟩
    intro i j lt _ x left right
    have gap := Nat.mul_le_mul_left (5*t) (show i+1 ≤ j by omega)
    rw [Nat.mul_succ] at gap
    unfold start at *
    omega
  exact Nat.not_succ_le_self k (Nat.le_trans count (high _ _ late cap))

theorem Run.excess_grows (r : Run u v n t) (h : LastCenter u v L) (hd : 5 ∣ n) :
    excess u v L (n+5*t) = excess u v L n + t*(2*L-5) := by
  have low := tail_lower h.size h.last hd
  rw [Nat.succ_mul] at low
  have high := Nat.mul_le_mul_left t (show 5 ≤ 2*L by have := h.size; omega)
  rw [Nat.mul_left_comm t 2] at high
  unfold excess
  rw [r t (Nat.le_refl _),Nat.mul_add 2,Nat.succ_mul,Nat.add_mul,Nat.mul_assoc 2 t,
    Nat.mul_sub,Nat.mul_left_comm t 2,Nat.succ_mul (2*weight u v n)]
  omega

end IMark.Long.OffsetGrid.LastCenter
