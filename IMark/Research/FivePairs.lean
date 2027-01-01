import IMark.LongGame

/-!
# A five-comparison obstruction for the two low score indicators

For a positive multiple n of six compare n and n/2 with the
offsets 0, -1, -2 and compare n and n/3 with the offsets 0, -1.
The two low score indicators cannot agree on all five pairs.
No phase classification or synchronization result is needed.
-/

namespace IMark.Long.FivePairs

variable {u v n a p m k : Nat}

/-- Compare the indicators of scores zero and one. -/
def Agree (u v n m : Nat) :=
  (value u v n = 0 ↔ value u v m = 0) ∧
  (value u v n = 1 ↔ value u v m = 1)

private def Targets (u v : Nat) (f : Nat → Nat) (i k : Nat) :=
  f (i+u)=k ∨ f (i+v)=k ∨ (2 ∣ i ∧ f (i/2)=k) ∨ (3 ∣ i ∧ f (i/3)=k)

private def LowRule (u v : Nat) (f : Nat → Nat) :=
  ∀ i, i ≤ 5 → ∀ k, k ≤ 1 →
    (f i=k → ¬Targets u v f i k) ∧ (k < f i → Targets u v f i k)

private theorem low_rule (hu : 0<u) (hv : u<v) (small : v≤4)
    (large : 9≤n) (dvd : 6 ∣ n)
    (half : ∀ j, j≤2 → Agree u v (n-j) (n/2-j))
    (third : ∀ j, j≤1 → Agree u v (n-j) (n/3-j)) :
    LowRule u v (fun i => value u v (n-i)) := by
  intro i hi k hk
  have target : Targets u v (fun j => value u v (n-j)) i k ↔
      k ∈ value u v (n-i-v) :: value u v (n-i-u) :: divValues u v (n-i) := by
    have first := half (i/2) (by omega)
    have second := third (i/3) (by omega)
    have op2 : 2 ∣ n-i → (n-i)/2=n/2-i/2 := by omega
    have op3 : 3 ∣ n-i → (n-i)/3=n/3-i/3 := by omega
    simp only [Targets,divValues,List.mem_cons,List.mem_map,mem_divisions,
      List.not_mem_nil,or_false]
    constructor
    · rintro (s|s|⟨dv,s⟩|⟨dv,s⟩)
      · exact .inr (.inl (by rw [Nat.sub_sub,s]))
      · exact .inl (by rw [Nat.sub_sub,s])
      · refine .inr (.inr ⟨_,⟨2,.inl rfl,by decide,by omega,by omega,rfl⟩,?_⟩)
        rw [op2 (by omega)]
        unfold Agree at first
        omega
      · refine .inr (.inr ⟨_,⟨3,.inr rfl,by decide,by omega,by omega,rfl⟩,?_⟩)
        rw [op3 (by omega)]
        unfold Agree at second
        omega
    rintro (s|s|⟨_,⟨d,h,_,_,dv,rfl⟩,s⟩)
    · exact .inr (.inl (by rw [← Nat.sub_sub,s]))
    · exact .inl (by rw [← Nat.sub_sub,s])
    rcases h with rfl|rfl
    · rw [op2 dv] at s
      unfold Agree at first
      exact .inr (.inr (.inl ⟨by omega,by omega⟩))
    rw [op3 dv] at s
    unfold Agree at second
    exact .inr (.inr (.inr ⟨by omega,by omega⟩))
  dsimp only
  rw [target,real_follows hu hv 0 _ (by omega)]
  exact ⟨fun e => e ▸ mex_not_mem _,mem_of_lt_mex⟩

private theorem impossible14 {f : Nat → Nat} (rule : LowRule 1 4 f)
    (adj : f 8=0 → f 9≠0) : False := by
  have ht (i) (le : i≤5) := And.intro (rule i le 0 (by decide)) (rule i le 1 (by decide))
  have t0 := ht 0 (by decide)
  have t1 := ht 1 (by decide)
  have t2 := ht 2 (by decide)
  have t3 := ht 3 (by decide)
  have t4 := ht 4 (by decide)
  have t5 := ht 5 (by decide)
  simp [Targets] at t0 t1 t2 t3 t4 t5
  grind

private theorem impossible23 {f : Nat → Nat} (rule : LowRule 2 3 f) : False := by
  have ht (i) (le : i≤5) := And.intro (rule i le 0 (by decide)) (rule i le 1 (by decide))
  have t0 := ht 0 (by decide)
  have t1 := ht 1 (by decide)
  have t2 := ht 2 (by decide)
  have t3 := ht 3 (by decide)
  have t4 := ht 4 (by decide)
  simp [Targets] at t0 t1 t2 t3 t4
  grind

/-- In the first game offsets 1 and 4 must carry both low colours.
If offset 1 carries colour 1, it cannot find colour 0 at either 2 or
5. Otherwise both 8 and 9 would have colour 0. In the second game,
offsets 2 and 3 carry both colours and 1 must be high, forcing 4 and
2 to coincide in spite of the half move at offset 4. -/
theorem obstruction (row : (u=1 ∧ v=4) ∨ (u=2 ∧ v=3))
    (pos : 0<n) (dvd : 6 ∣ n)
    (half : ∀ j, j≤2 → Agree u v (n-j) (n/2-j))
    (third : ∀ j, j≤1 → Agree u v (n-j) (n/3-j)) : False := by
  by_cases small : n=6
  · subst n
    rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (by unfold Agree; decide +kernel : ¬Agree 1 4 6 3) (half 0 (by decide))
    exact (by unfold Agree; decide +kernel : ¬Agree 2 3 6 3) (half 0 (by decide))
  have rule := low_rule (by omega : 0<u) (by omega) (by omega) (by omega) dvd half third
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply impossible14 rule
    intro z s
    rw [value_eq, mex_eq_zero_iff] at z
    apply z
    refine List.mem_map.mpr ⟨n-9,?_,s⟩
    simp [moves,IMark.moves,show 4≤n-8 by omega,show 1≤n-8 by omega,
      show n-8-1=n-9 by omega]
  exact impossible23 rule

/-- The starting index is a multiple of p or one of its two
predecessors. Expressed in terms of divisibility to cover p = 1,2. -/
def Hit (u v p i : Nat) :=
  (p ∣ i ∨ p ∣ i+1 ∨ p ∣ i+2) ∧ ¬Agree u v i (i+p)

instance (u v p i : Nat) : Decidable (Hit u v p i) := by
  unfold Hit Agree
  infer_instance

private theorem shift {b x : Nat}
    (same : ∀ i, a ≤ i → i+p ≤ b → ¬Hit u v p i)
    (lo : a ≤ x) (hi : x+k*p ≤ b) (r : p ∣ x ∨ p ∣ x+1 ∨ p ∣ x+2) :
    Agree u v x (x+k*p) := by
  induction k with
  | zero => simp [Agree]
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hi ⊢
    obtain ⟨z,s⟩ := ih (by omega)
    have rest : Agree u v (x+k*p) (x+k*p+p) := by
      apply Classical.byContradiction
      intro bad
      apply same _ (by omega) hi
      refine ⟨?_,bad⟩
      have add := Nat.dvd_mul_left p k
      rcases r with h|h|h
      · exact .inl (Nat.dvd_add h add)
      · exact .inr (.inl (by rw [Nat.add_right_comm]; exact Nat.dvd_add h add))
      exact .inr (.inr (by rw [Nat.add_right_comm]; exact Nat.dvd_add h add))
    exact ⟨z.trans rest.1,s.trans rest.2⟩

private theorem residue (pos : 2≤k*p) (small : m≤2) :
    p ∣ k*p-m ∨ p ∣ k*p-m+1 ∨ p ∣ k*p-m+2 := by
  have dv := Nat.dvd_mul_left p k
  rcases (by omega : m=0 ∨ m=1 ∨ m=2) with rfl|rfl|rfl
  · exact .inl dv
  · exact .inr (.inl (by rwa [Nat.sub_add_cancel (by omega)]))
  exact .inr (.inr (by rwa [Nat.sub_add_cancel (by omega)]))

/-- Every interval [a,3a+6p] contains both endpoints of a
discrepant comparison at distance p. -/
theorem interval (row : (u=1 ∧ v=4) ∨ (u=2 ∧ v=3)) (pos : 0<p) (a : Nat) :
    ∃ i, a ≤ i ∧ i+p ≤ 3*a+6*p ∧ Hit u v p i := by
  apply Classical.byContradiction
  intro no
  have same (i) (lo : a≤i) (hi : i+p≤3*a+6*p) : ¬Hit u v p i :=
    fun bad => no ⟨i,lo,hi,bad⟩
  let k := a/(2*p)+1
  have bound : a < 2*(k*p) ∧ 2*(k*p) ≤ a+2*p := by
    have eq := Nat.div_add_mod a (2*p)
    have rem := Nat.mod_lt a (by omega : 0<2*p)
    unfold k
    rw [Nat.succ_mul (a/(2*p)) p]
    rw [Nat.mul_comm (2*p), Nat.mul_left_comm (a/(2*p))] at eq
    omega
  apply obstruction (n := 6*(k*p)) row (by omega) (by omega)
  · intro j le
    have h := shift (k := 3*k) (x := 6*(k*p)/2-j) same (by omega)
      (by rw [Nat.mul_assoc];omega)
      (by rw [show 6*(k*p)/2=3*k*p by rw [Nat.mul_assoc];omega]
          exact residue (by rw [Nat.mul_assoc];omega) le)
    rw [Nat.mul_assoc,show 6*(k*p)/2-j+3*(k*p)=6*(k*p)-j by omega] at h
    exact ⟨h.1.symm,h.2.symm⟩
  intro j le
  have h := shift (k := 4*k) (x := 6*(k*p)/3-j) same (by omega)
    (by rw [Nat.mul_assoc];omega)
    (by rw [show 6*(k*p)/3=2*k*p by rw [Nat.mul_assoc];omega]
        exact residue (by rw [Nat.mul_assoc];omega) (by omega))
  rw [Nat.mul_assoc,show 6*(k*p)/3-j+4*(k*p)=6*(k*p)-j by omega] at h
  exact ⟨h.1.symm,h.2.symm⟩

private theorem choose_hits (row : (u=1 ∧ v=4) ∨ (u=2 ∧ v=3)) (pos : 0<p) (k a : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length=k ∧
      ∀ i ∈ xs, a ≤ i ∧ 2*i+(5*p+1) < 3^k*(2*a+(5*p+1)) ∧ Hit u v p i := by
  induction k generalizing a with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨i,lo,up,diff⟩ := interval row pos a
    obtain ⟨xs,nd,len,h⟩ := ih (3*a+5*p+1)
    have fresh : i ∉ xs := fun e => by have := (h i e).1;omega
    refine ⟨i::xs,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [len],?_⟩
    intro j hj
    rw [Nat.pow_succ,Nat.mul_assoc,
      show 3*(2*a+(5*p+1))=2*(3*a+5*p+1)+(5*p+1) by omega]
    rcases List.mem_cons.mp hj with rfl|rest
    · have size := Nat.le_mul_of_pos_left (2*(3*a+5*p+1)+(5*p+1))
        (Nat.pow_pos (by decide : 0<3) : 0<3^k)
      exact ⟨lo,by omega,diff⟩
    obtain ⟨low,high,bad⟩ := h j rest
    exact ⟨by omega,high,bad⟩

/-- Counting only the last three residue classes already gives a
logarithmic lower bound on every prefix. -/
theorem prefix_count (row : (u=1 ∧ v=4) ∨ (u=2 ∧ v=3)) (pos : 0<p) (N k : Nat)
    (large : 3^k*(5*p+1) ≤ 2*N+(5*p+1)) :
    k ≤ ((List.range N).filter fun i => decide (Hit u v p i)).length := by
  obtain ⟨xs,nd,len,h⟩ := choose_hits row pos k 0
  rw [← len]
  apply nd.length_le_of_subset
  intro i hi
  obtain ⟨_,up,diff⟩ := h i hi
  rw [Nat.mul_zero,Nat.zero_add] at up
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true diff⟩

end IMark.Long.FivePairs
