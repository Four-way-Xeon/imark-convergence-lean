import IMark.Research.CascadePhase

/-!
# One arithmetic progression avoiding all missing windows

One unit of loss can invalidate twelve short tests at each scale.
If the progression step is bigger than this total cost, one residue
class works simultaneously for every position and every scale tested.
-/

namespace IMark.Long.Cascade.Change

open Rank Density PhaseDensity SlidingGrid

variable {u v n m k i j d t H T : Nat} {L : List Nat}

/-- Count distinct witnesses in a list which need not be duplicate-free. -/
theorem charge {P : Nat → Nat → Prop}
    (witness : ∀ i, i < k → ∃ x ∈ L, P i x)
    (disjoint : ∀ i j, i < j → j < k → ∀ x, P i x → P j x → False) :
    k ≤ L.length := by
  have choose (i) : ∃ x, i < k → x ∈ L ∧ P i x := by
    by_cases h : i < k
    · obtain ⟨x,a,b⟩ := witness i h
      exact ⟨x,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp choose
  have uniq : ((List.range k).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    intro eq
    exact disjoint i j ij hj (f j) (eq ▸ (hf i hi).2) (hf j hj).2
  have sub : (List.range k).map f ⊆ L := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    exact (hf i (List.mem_range.mp h)).1
  simpa using uniq.length_le_of_subset sub

def Covers (u v T : Nat) (L : List Nat) :=
  ∀ n, n < T → n ∉ L → window u v n = 2

theorem survey (g : Star u v) (T : Nat) :
    ∃ L, L.length ≤ total (deficit u v) 0 T ∧ Covers u v T L := by
  suffices ∀ a w, ∃ L : List Nat, L.length ≤ total (deficit u v) a w ∧
      ∀ n, a ≤ n → n < a+w → n ∉ L → window u v n = 2 by
    obtain ⟨l,h,all⟩ := this 0 T
    exact ⟨l,h,fun n hn => all n (Nat.zero_le _) (by omega)⟩
  intro a w
  induction w generalizing a with
  | zero => exact ⟨[],Nat.le_refl _,by intro n h e; omega⟩
  | succ w ih =>
    obtain ⟨l,hl,f⟩ := ih (a+1)
    by_cases e : window u v a = 2
    · refine ⟨l,by rw [total]; omega,?_⟩
      intro n lo hi miss
      by_cases eq : n=a
      · rwa [eq]
      exact f n (by omega) (by omega) miss
    refine ⟨a::l,?_,?_⟩
    · have lim := (window_info g a).1
      rw [List.length_cons,total,deficit]
      omega
    intro n lo hi miss
    simp only [List.mem_cons,not_or] at miss
    exact f n (by omega) (by omega) miss.2

theorem Covers.full (cov : Covers u v T L) (hi : n+12 ≤ T)
    (absent : ∀ i, n ≤ i → i < n+12 → i ∉ L) : Full u v n := by
  intro t ht
  exact cov _ (by omega) (absent _ (by omega) (by omega))

def factor (k i : Nat) := 2^(i/k)*3^(i%k)

theorem factor_pos (k i : Nat) : 0 < factor k i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem coordinates (hk : 0 < k) (hi : i < k*k) : i/k < k ∧ i%k < k :=
  ⟨(Nat.div_lt_iff_lt_mul hk).mpr hi,Nat.mod_lt _ hk⟩

theorem factor_le (hk : 0 < k) (hi : i < k*k) : factor k i ≤ 6^k := by
  obtain ⟨a,b⟩ := coordinates hk hi
  rw [show 6^k = 2^k*3^k by rw [← Nat.mul_pow]]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem factor_ne (ij : i < j) : factor k i ≠ factor k j := by
  intro eq
  unfold factor at eq
  have less {a b c d : Nat} (e : 2^a*3^b = 2^c*3^d) : a ≤ c :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((by decide : Nat.Coprime 2 3).pow a d).dvd_of_dvd_mul_right
        (by rw [← e]; exact Nat.dvd_mul_right _ _))
  have a := Nat.le_antisymm (less eq) (less eq.symm)
  rw [a] at eq
  have b := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  have c : i%k = j%k := by
    rcases Nat.lt_trichotomy (i%k) (j%k) with lt|same|gt
    · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) lt) b)
    · exact same
    exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) gt) b.symm)
  have e := Nat.div_add_mod i k
  rw [a,c,Nat.div_add_mod] at e
  omega

private def forbidden (k H : Nat) (L : List Nat) : List Nat :=
  L.flatMap fun x => (List.range (k*k)).flatMap fun i =>
    (List.range 12).map fun j => (x-j)/factor k i%H

private theorem size (k H : Nat) (L : List Nat) :
    (forbidden k H L).length = L.length*(k*k*12) := by
  have one (x : Nat) (l : List Nat) :
      (l.flatMap fun i => (List.range 12).map fun j => (x-j)/factor k i%H).length =
        l.length*12 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  induction L with
  | nil => simp [forbidden]
  | cons a L ih =>
    unfold forbidden at *
    rw [List.flatMap_cons,List.length_append,one,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- A single residue class avoids all bad tests at every smooth
scale in the square. -/
theorem avoid (cov : Covers u v T L) (hk : 0 < k)
    (low : L.length*(k*k*12) < H) :
    ∃ t, t < H ∧ ∀ n, n%H = t → 6^k*n+12 ≤ T → Square u v n k := by
  have pick : ∃ t, t < H ∧ t ∉ forbidden k H L := by
    apply Classical.byContradiction
    intro no
    have sub : List.range H ⊆ forbidden k H L := by
      intro i hi
      exact Classical.byContradiction fun e => no ⟨i,List.mem_range.mp hi,e⟩
    have lim := List.nodup_range.length_le_of_subset sub
    rw [List.length_range,size] at lim
    omega
  obtain ⟨t,ht,miss⟩ := pick
  refine ⟨t,ht,?_⟩
  intro n res large i j hi hj
  let a := k*i+j
  have small : a < k*k := by
    have le := Nat.mul_le_mul_left k (by omega : i+1 ≤ k)
    rw [Nat.mul_succ] at le
    unfold a
    omega
  have eq : factor k a = 2^i*3^j := by
    unfold factor a
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hj,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,Nat.zero_add]
  rw [← eq]
  have lim := Nat.mul_le_mul_right n (factor_le hk small)
  apply cov.full (by omega)
  intro b lo high mem
  apply miss
  apply List.mem_flatMap.mpr
  refine ⟨b,mem,List.mem_flatMap.mpr ⟨a,List.mem_range.mpr small,?_⟩⟩
  refine List.mem_map.mpr ⟨b-factor k a*n,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_sub_self lo,Nat.mul_div_cancel_left _ (factor_pos _ _),res]

end IMark.Long.Cascade.Change
