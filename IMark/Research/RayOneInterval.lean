import IMark.Research.ComplexityDriverPhases
import IMark.Research.RayPointwise

/-!
# Interval subtractions and several divisors avoiding one residue

Sopena's Theorem 4 (arXiv:1509.04199) gives the losing positions for
S={1,...,t−1} with one divisor d not congruent to 1 modulo t.
For any nonempty finite list of such divisors, the same formula holds
with d the least divisor. We prove this directly, without a coprimality
condition.
-/

namespace IMark.Driven.IntervalSteps

structure Interval (R : Rules) (t : Nat) : Prop where
  gt : 1 < t
  steps : ∀ s, s ∈ R.S ↔ 0 < s ∧ s < t

def Missing (R : Rules) (t r : Nat) := ∀ e ∈ R.D, e%t ≠ r
def Least (R : Rules) (d : Nat) := d ∈ R.D ∧ ∀ e ∈ R.D, d ≤ e
def Zero (t d n : Nat) := (n < d*t ∧ n%t=0) ∨ (d*t ≤ n ∧ n%t=1)

variable {R : Rules} {t d n s m e : Nat}

private theorem minimum (D : List Nat) (h : D ≠ []) :
    ∃ d ∈ D, ∀ e ∈ D, d ≤ e := by
  induction D with
  | nil => contradiction
  | cons a D ih =>
    by_cases empty : D=[]
    · subst D;exact ⟨a,by simp,by simp⟩
    obtain ⟨d,mem,low⟩ := ih empty
    by_cases le : a ≤ d
    · refine ⟨a,by simp,?_⟩
      intro e em
      rcases List.mem_cons.mp em with rfl|m
      · omega
      exact Nat.le_trans le (low e m)
    refine ⟨d,List.mem_cons_of_mem _ mem,?_⟩
    intro e em
    rcases List.mem_cons.mp em with rfl|m
    · omega
    exact low e m

theorem least (h : R.D ≠ []) : ∃ d, Least R d := minimum R.D h

private theorem spaced (lt : m < n) (same : m%t=n%t) : m+t ≤ n := by
  have h := Nat.div_add_mod m t
  have g := Nat.div_add_mod n t
  have l : m/t < n/t := by
    by_cases e : n/t ≤ m/t
    · have := Nat.mul_le_mul_left t e;omega
    omega
  have u := Nat.mul_le_mul_left t l
  rw [Nat.mul_succ] at u
  omega

private theorem distance (left : Zero t d m) (right : Zero t d n) (lt : m < n) : m+t ≤ n := by
  rcases left with ⟨a,u⟩|⟨a,u⟩ <;> rcases right with ⟨b,v⟩|⟨b,v⟩
  · exact spaced lt (u.trans v.symm)
  · exact Nat.le_trans (spaced a (by rw [u,Nat.mul_mod_left])) b
  · omega
  exact spaced lt (u.trans v.symm)

private theorem previous (ht : 1 < t) (notZ : ¬Zero t d n) (edge : n ≠ d*t) :
    ∃ s, 0 < s ∧ s < t ∧ s ≤ n ∧ Zero t d (n-s) := by
  by_cases early : n < d*t
  · have rem := Nat.mod_lt n (by omega : 0 < t)
    have eq := Nat.div_add_mod n t
    have h : n%t ≠ 0 := fun e => notZ (.inl ⟨early,e⟩)
    refine ⟨n%t,Nat.pos_of_ne_zero h,rem,by omega,.inl ⟨by omega,?_⟩⟩
    rw [show n-n%t=t*(n/t) by omega,Nat.mul_mod_right]
  have top : d ≤ (n-1)/t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have low := Nat.mul_le_mul_right t top
  rw [Nat.mul_comm ((n-1)/t)] at low
  have rem := Nat.mod_lt (n-1) (by omega : 0 < t)
  have eq := Nat.div_add_mod (n-1) t
  have z : Zero t d (n-(n-1)%t) := by
    refine .inr ⟨by omega,?_⟩
    rw [show n-(n-1)%t=1+t*((n-1)/t) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  by_cases r : (n-1)%t=0
  · rw [r,Nat.sub_zero] at z;contradiction
  exact ⟨_,Nat.pos_of_ne_zero r,rem,by omega,z⟩

private theorem division (hd : 1 < d) (le : d ≤ e) (miss : e%t ≠ 1) (pos : 0 < m)
    (prev : Zero t d m) (now : Zero t d (e*m)) : False := by
  rcases now with ⟨small,_⟩|⟨_,r⟩
  · have cap : m < t := by
      by_cases low : t ≤ m
      · have := Nat.mul_le_mul le low;omega
      omega
    have grow := Nat.le_mul_of_pos_left m (by omega : 0 < e)
    rcases prev with ⟨_,v⟩|⟨_,_⟩
    · rw [Nat.mod_eq_of_lt cap] at v;omega
    omega
  rw [Nat.mul_mod] at r
  rcases prev with ⟨_,v⟩|⟨_,v⟩
  · rw [v,Nat.mul_zero,Nat.zero_mod] at r;omega
  rw [v,Nat.mul_one,Nat.mod_mod] at r
  contradiction

theorem zeros (h : Interval R t) (anti : Missing R t 1) (m : Least R d) (n : Nat) :
    R.value n=0 ↔ Zero t d n := by
  have ht := h.gt
  have hd := R.divs _ m.1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [R.value_eq,mex_eq_zero_iff]
    constructor
    · intro safe
      by_cases edge : n=d*t
      · have lt : t < d*t := by
          simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hd (by omega : 0 < t)
        have z : Zero t d t := .inl ⟨lt,Nat.mod_self _⟩
        have mem : t ∈ R.moves n := List.mem_append_right _ (mem_divisions.mpr
          ⟨d,m.1,hd,by omega,by rw [edge];exact Nat.dvd_mul_right _ _,
            by rw [edge,Nat.mul_div_cancel_left _ (by omega)]⟩)
        exact False.elim (safe (List.mem_map.mpr ⟨t,mem,(ih t (by omega)).mpr z⟩))
      apply Classical.byContradiction
      intro bad
      obtain ⟨s,pos,small,lo,z⟩ := previous ht bad edge
      exact safe (List.mem_map.mpr ⟨_,R.sub_move ((h.steps s).mpr ⟨pos,small⟩) lo,
        (ih _ (by omega)).mpr z⟩)
    rintro z bad
    obtain ⟨y,mem,v⟩ := List.mem_map.mp bad
    have short := R.smaller mem
    have p := (ih _ short).mp v
    rcases List.mem_append.mp mem with sub|div
    · obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp sub
      have := (h.steps _).mp hs
      have := distance p z short
      split at e
      · have := Option.some.inj e;omega
      contradiction
    obtain ⟨e,mem,_,pos,dv,eq⟩ := mem_divisions.mp div
    have prod : e*y=n := by rw [← eq,Nat.mul_div_cancel' dv]
    have py : 0 < y := by
      by_cases c : y=0
      · rw [c,Nat.mul_zero] at prod;omega
      omega
    exact division hd (m.2 _ mem) (anti _ mem) py p (by rwa [prod])

end IMark.Driven.IntervalSteps
