import Std

/-!
# Integer phase constraints on multiplicative scales

Everything is in integers, including the approximation between products
of powers of four and three. No independence assumption on the scales
or asymptotic equidistribution theorem is needed.
-/

namespace IMark.Long.PhaseScale

private theorem finite_bound (y : Nat → Int) (N : Nat) :
    ∃ k : Nat, ∀ n < N, -((k : Int)+2) ≤ y n ∧ y n ≤ (k : Int)+2 := by
  induction N with
  | zero => exact ⟨0, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+(y n).natAbs, ?_⟩
    intro i hi
    by_cases e : i = n
    · subst i; omega
    have := hk i (by omega)
    omega

/-- A bounded error in the three-to-one relation alone implies the
eventual bound two. Each pass to a later tail removes one unit of excess. -/
theorem eventually_two (y : Nat → Int) (N : Nat)
    (h : ∀ n, N ≤ n → -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2) :
    ∃ M, ∀ n, M ≤ n → -2 ≤ y n ∧ y n ≤ 2 := by
  obtain ⟨k,hk⟩ := finite_bound y (N+1)
  have all (n : Nat) : -((k : Int)+2) ≤ y n ∧ y n ≤ (k : Int)+2 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < N+1
      · exact hk n hn
      have := h n (by omega)
      have he := ih (n/3) (by omega)
      omega
  clear hk
  have shrink (j : Nat) (t : Nat)
      (e : ∀ n, t ≤ n → -((j : Int)+2) ≤ y n ∧ y n ≤ (j : Int)+2) :
      ∃ M, ∀ n, M ≤ n → -2 ≤ y n ∧ y n ≤ 2 := by
    induction j generalizing t with
    | zero => exact ⟨t, fun n hn => by have := e n hn; omega⟩
    | succ j ih =>
      apply ih (N+3*t)
      intro n hn
      have := h n (by omega)
      have he := e (n/3) (by omega)
      omega
  exact shrink k 0 (fun n _ => all n)

def Smooth (n : Nat) := ∃ i j : Nat, n = 4^i * 3^j

private theorem Smooth.pos {n : Nat} (h : Smooth n) : 0 < n := by
  obtain ⟨i,j,rfl⟩ := h
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem Smooth.pow {n : Nat} (h : Smooth n) (k : Nat) : Smooth (n^k) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i*k, j*k, by rw [Nat.mul_pow, Nat.pow_mul, Nat.pow_mul]⟩

private theorem collision (m : Nat) (f : Nat → Nat) (h : ∀ i ≤ m, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  apply Classical.byContradiction
  intro bad
  have nd : ((List.range (m+1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact fun e => bad ⟨i,j,hij,by omega,e⟩
  have sub : (List.range (m+1)).map f ⊆ List.range m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i (by have := List.mem_range.mp hi; omega))
  have := nd.length_le_of_subset sub
  simp at this
  omega

-- Normalize the first m+1 powers of 3 into [4^m,4^(m+1)).
private def scale (m j : Nat) := 4^(m - (3^j).log2 / 2) * 3^j

private theorem normalized {i m : Nat} (h : i ≤ m) :
    4^m ≤ scale m i ∧ scale m i < 4 * 4^m := by
  let t := (3^i).log2 / 2
  have h₁ : 4^t ≤ 3^i := by
    rw [show 4^t = 2^(2*t) by rw [Nat.pow_mul]]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
      (Nat.log2_self_le (by exact Nat.ne_of_gt (Nat.pow_pos (by decide))))
  have h₂ : 3^i < 4^(t+1) := by
    rw [show 4^(t+1) = 2^(2*(t+1)) by rw [Nat.pow_mul]]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
  have ht : t ≤ m := by
    by_cases e : t ≤ m
    · exact e
    have hh : 3^i ≤ 4^m :=
      Nat.le_trans (Nat.pow_le_pow_left (by decide) i) (Nat.pow_le_pow_right (by decide) h)
    have hlt : 4^m < 4^t := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have he : 4^(m-t)*4^t = 4^m := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  change 4^m ≤ 4^(m-t)*3^i ∧ 4^(m-t)*3^i < 4 * 4^m
  constructor
  · exact he ▸ Nat.mul_le_mul_left (4^(m-t)) h₁
  · have hv := Nat.mul_lt_mul_of_pos_left h₂
      (show 0 < 4^(m-t) from Nat.pow_pos (by decide))
    rwa [Nat.pow_succ, ← Nat.mul_assoc, he, Nat.mul_comm (4^m) 4] at hv

private theorem distinct {i j m : Nat} (h : i < j) : scale m i ≠ scale m j := by
  let t := fun n : Nat => m - (3^n).log2 / 2
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt h
  intro e
  change 4^(t i) * 3^i = 4^(t j) * 3^j at e
  have eq : 4^(t i) = (4^(t j) * 3^k)*3 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3^i from Nat.pow_pos (by decide))
    rw [e, show 3^j = 3^(i+k+1) by rw [hk], Nat.pow_succ, Nat.pow_add]
    ac_rfl
  have he : 4^(t i)%3 = 1 := by rw [Nat.pow_mod]; simp
  omega

-- Partition [4^m,4^(m+1)) into bins of width 4^m / M using exact division.
def box (M : Nat) := 4 * 4^(4*M)

/-- Two smooth factors within relative distance 1/M. -/
theorem close (M : Nat) (hp : 0 < M) :
    ∃ a b : Nat, Smooth a ∧ Smooth b ∧ a < b ∧ M*b < (M+1)*a ∧ b ≤ box M := by
  let m := 4*M
  let x := 4^m
  have hx : 0 < x := Nat.pow_pos (by decide)
  let f := fun i => M*scale m i / x
  have bound (i) (hi : i ≤ m) : f i < m := by
    apply (Nat.div_lt_iff_lt_mul hx).mpr
    have h := Nat.mul_lt_mul_of_pos_left (normalized hi).2 hp
    rw [← Nat.mul_assoc, Nat.mul_comm M 4] at h
    exact h
  obtain ⟨i,j,hij,hj,he⟩ := collision m f bound
  have ratio {p q : Nat} (ep : p ≤ m) (e : f p = f q) :
      M*scale m q < (M+1)*scale m p := by
    have e₁ : M*scale m q < (f q+1)*x := (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_self _)
    have e₂ : f p*x ≤ M*scale m p := Nat.div_mul_le_self _ _
    have e₃ : x ≤ scale m p := (normalized ep).1
    rw [← e, Nat.succ_mul] at e₁
    rw [Nat.succ_mul]
    omega
  have hs (l) : Smooth (scale m l) := ⟨_,_,rfl⟩
  rcases Nat.lt_or_gt_of_ne (distinct (m := m) hij) with hh|hh
  · exact ⟨_,_,hs i,hs j,hh,ratio (by omega) he,Nat.le_of_lt (normalized hj).2⟩
  · exact ⟨_,_,hs j,hs i,hh,ratio hj he.symm,Nat.le_of_lt (normalized (Nat.le_trans (Nat.le_of_lt hij) hj)).2⟩

/-- The first power at which the larger factor wins by a factor of two. -/
theorem overtakes {a b : Nat} (ha : 0 < a) (hab : a < b) :
    ∃ k : Nat, b^k < 2*a^k ∧ 2*a^(k+1) ≤ b^(k+1) ∧ k+1 ≤ a := by
  have growing (k : Nat) : (a+k)*a^k ≤ a*b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : (a+k.succ)*a ≤ (a+k)*b := by
        have ht := Nat.mul_le_mul_left (a+k) (show a+1 ≤ b by omega)
        rw [Nat.mul_succ] at ht
        rw [Nat.add_succ, Nat.succ_mul]
        omega
      rw [Nat.pow_succ, Nat.pow_succ]
      calc
        _ = (a+k.succ)*a*a^k := by ac_rfl
        _ ≤ (a+k)*b*a^k := Nat.mul_le_mul_right _ hh
        _ = (a+k)*a^k*b := by ac_rfl
        _ ≤ a*b^k*b := Nat.mul_le_mul_right _ ih
        _ = _ := by ac_rfl
  have h : 2*a^a ≤ b^a := by
    by_cases he : 2*a^a ≤ b^a
    · exact he
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le he) ha
    rw [← Nat.mul_assoc, Nat.mul_two] at hh
    exact False.elim (Nat.not_lt_of_le (growing a) hh)
  suffices go : ∀ i : Nat, 2*a^i ≤ b^i →
      ∃ k : Nat, b^k < 2*a^k ∧ 2*a^(k+1) ≤ b^(k+1) ∧ k+1 ≤ i from go a h
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    by_cases he : 2*a^i ≤ b^i
    · obtain ⟨k, h₁,h₂,h₃⟩ := ih he
      exact ⟨k,h₁,h₂,by omega⟩
    exact ⟨i,by omega,hi,Nat.le_refl _⟩

/-- There are arbitrarily close positive factors, the smaller containing
an odd number of twos and the larger an even number of twos. -/
theorem approximation_bounded (M : Nat) (hp : 0 < M) :
    ∃ a b : Nat, Smooth a ∧ Smooth b ∧ 2*a ≤ b ∧ M*b < (M+1)*(2*a) ∧ b ≤ (box M)^(box M) := by
  obtain ⟨r,s,hr,hs,lt,h,hb⟩ := close M hp
  obtain ⟨k,h₁,h₂,h₃⟩ := overtakes hr.pos lt
  have large := hs.pos
  have sz : s^(k+1) ≤ (box M)^(box M) := Nat.le_trans (Nat.pow_le_pow_left hb _)
    (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨_,_,hr.pow (k+1),hs.pow (k+1),h₂,?_,sz⟩
  calc
    M*s^(k+1) = M*s*s^k := by rw [Nat.pow_succ]; ac_rfl
    _ < ((M+1)*r)*s^k := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hs.pos)
    _ < ((M+1)*r)*(2*r^k) := Nat.mul_lt_mul_of_pos_left h₁ (Nat.mul_pos (by omega) hr.pos)
    _ = (M+1)*(2*r^(k+1)) := by rw [Nat.pow_succ]; ac_rfl

theorem approximation (M : Nat) (hp : 0 < M) :
    ∃ a b : Nat, Smooth a ∧ Smooth b ∧ 2*a ≤ b ∧ M*b < (M+1)*(2*a) := by
  obtain ⟨a,b,ha,hb,h₁,h₂,_⟩ := approximation_bounded M hp
  exact ⟨a,b,ha,hb,h₁,h₂⟩

-- Values of magnitude at least two retain their sign under division
-- by four and by three. Under division by two they change sign.
private def Preserves (y : Nat → Int) (N T d : Nat) : Prop :=
  ∀ n, n ≤ T → N ≤ n/d → (2 ≤ y n → 2 ≤ y (n/d)) ∧ (y n ≤ -2 → y (n/d) ≤ -2)

private theorem Preserves.mul {y : Nat → Int} {N T d e : Nat}
    (hd : Preserves y N T d) (he : Preserves y N T e) : Preserves y N T (d*e) := by
  intro n ht hn
  rw [← Nat.div_div_eq_div_mul] at hn ⊢
  have f := hd n ht (Nat.le_trans hn (Nat.div_le_self _ _))
  have g := he (n/d) (Nat.le_trans (Nat.div_le_self _ _) ht) hn
  exact ⟨g.1 ∘ f.1, g.2 ∘ f.2⟩

private theorem Preserves.pow {y : Nat → Int} {N T d : Nat}
    (hd : Preserves y N T d) (k : Nat) : Preserves y N T (d^k) := by
  induction k with
  | zero => intro n _; simp
  | succ k ih => rw [Nat.pow_succ]; exact ih.mul hd

private theorem nearby {a b M n : Nat} (ha : 0 < a) (hab : a ≤ b)
    (h : M*b < (M+1)*a) (ht : n < M*b) : n/b ≤ n/a ∧ n/a ≤ n/b+1 := by
  refine ⟨Nat.div_le_div_left hab ha, ?_⟩
  have hq := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr ht
  have h₁ : n < (n/b+1)*b := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mp (Nat.lt_succ_self _)
  have h₂ := Nat.mul_le_mul_right (b-a) (show n/b+1 ≤ M by omega)
  rw [Nat.mul_sub, Nat.mul_sub] at h₂
  rw [Nat.succ_mul] at h
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul ha).mpr
  rw [Nat.succ_mul (n/b+1)]
  have h₃ := Nat.mul_le_mul_left (n/b+1) hab
  omega

/-- Explicit worst-case cutoff. This number is intended for theory.
The proof uses a much smaller cutoff whenever a better pair of
approximating factors is available. -/
def smallTime (N : Nat) :=
  let q := box (4*(N+1))
  (N+1) * q^q

/-- The two scale inequalities force a phase to stay within one unit
of its centre, eventually. A large deviation would reproduce both signs
at indices differing by at most one. -/
theorem finite_small (y : Nat → Int) (N T : Nat)
    (h : ∀ n, N ≤ n → n ≤ T → -1 ≤ y (n+1) - y n ∧ y (n+1) - y n ≤ 1 ∧
      -2 ≤ 2*y n + y (n/2) ∧ 2*y n + y (n/2) ≤ 2 ∧
      -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2) :
    ∀ n, smallTime N ≤ n → n ≤ T → -1 ≤ y n ∧ y n ≤ 1 := by
  have by4 : Preserves y N T 4 := by
    intro n ht hn
    have h₀ := h n (by omega) ht
    have h₁ := h (n/2) (by omega) (by omega)
    rw [show n/2/2 = n/4 by omega] at h₁
    omega
  have by3 : Preserves y N T 3 := by
    intro n ht hn
    have := h n (by omega) ht
    omega
  have keep (d : Nat) (hd : Smooth d) : Preserves y N T d := by
    obtain ⟨i,j,rfl⟩ := hd
    exact (by4.pow i).mul (by3.pow j)
  let M := 4*(N+1)
  obtain ⟨a,b,ha,hb,hab,close,sz⟩ := approximation_bounded M (by unfold M; omega)
  let cutoff := (N+1)*b
  have hb' := hb.pos
  have ha' := ha.pos
  have hc : 0 < cutoff := Nat.mul_pos (by omega) hb'
  suffices go : ∀ n, cutoff ≤ n → n ≤ T → -1 ≤ y n ∧ y n ≤ 1 by
    exact fun n hn => go n (Nat.le_trans (Nat.mul_le_mul_left (N+1) sz) hn)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn htop
    by_cases big : cutoff ≤ n/4
    · have ge : N ≤ cutoff :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hb')
      have h₁ := ih (n/4) (by omega) big (by omega)
      have h₂ := by4 n htop (by omega)
      omega
    have ht : n < M*b := by
      rw [show M*b = 4*cutoff from Nat.mul_assoc _ _ _]
      omega
    have h₁ : N+1 ≤ n/b := (Nat.le_div_iff_mul_le hb').mpr hn
    have h₂ := nearby (by omega : 0 < 2*a) hab close ht
    have high := keep b hb n htop (by omega)
    have low := keep a ha (n/2) (by omega) (by rw [Nat.div_div_eq_div_mul]; omega)
    rw [Nat.div_div_eq_div_mul] at low
    have flip := h n (by have := Nat.div_le_self n b; omega) htop
    have adj := h (n/b) (by omega) (by have := Nat.div_le_self n b; omega)
    have eq : n/(2*a) = n/b ∨ n/(2*a) = n/b+1 := by omega
    rcases eq with e|e <;> rw [e] at low <;> omega

theorem eventually_small (y : Nat → Int) (N : Nat)
    (h : ∀ n, N ≤ n → -1 ≤ y (n+1) - y n ∧ y (n+1) - y n ≤ 1 ∧
      -2 ≤ 2*y n + y (n/2) ∧ 2*y n + y (n/2) ≤ 2 ∧
      -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2) :
    ∃ M, ∀ n, M ≤ n → -1 ≤ y n ∧ y n ≤ 1 :=
  ⟨smallTime N, fun n hn => finite_small y N n (fun i hi _ => h i hi) n hn (Nat.le_refl n)⟩

end IMark.Long.PhaseScale
