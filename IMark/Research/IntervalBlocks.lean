import IMark.Research.IntervalClock

/-!
# Verifying the two periodic parts between exceptional heaps

Intervals A and B alternate. A lists 0,...,t-1 in order. The B
formula is expressed relative to the *preceding* exceptional heap.
At residue zero its score is t-1, at residue t-1 it is zero.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d n m a b k j i : Nat}

def Left (R : Rules) (t a b : Nat) :=
  ∀ n, a ≤ n → n < b → R.value n = (n-a)%t

def Right (R : Rules) (t a b : Nat) :=
  ∀ n, a < n → n < b → R.value n = swap t ((n-a)%t)

structure Pattern (R : Rules) (t d i : Nat) : Prop where
  left : Left R t (start t d i) (alpha d i)
  top : R.value (alpha d i) = t
  right : Right R t (alpha d i) (beta t d i)
  bot : R.value (beta t d i) = t

theorem moves_iff (c : Clock R t d) :
    k ∈ (R.moves n).map R.value ↔
      (∃ m, m < n ∧ n < m+t ∧ R.value m = k) ∨ k ∈ R.inputs n := by
  rw [Rules.moves, List.map_append, List.mem_append]
  apply or_congr_left
  constructor
  · intro h
    obtain ⟨m,hg,eq⟩ := List.mem_map.mp h
    obtain ⟨s,hs,he⟩ := List.mem_filterMap.mp hg
    obtain ⟨_,lt⟩ := (c.steps s).mp hs
    split at he
    · simp only [Option.some.injEq] at he
      exact ⟨m,by omega,by omega,eq⟩
    contradiction
  · rintro ⟨m,l,h,e⟩
    exact List.mem_map.mpr ⟨m,List.mem_filterMap.mpr
      ⟨n-m,(c.steps _).mpr ⟨by omega,by omega⟩,by
        rw [ite_eq_left (by omega),show n-(n-m) = m by omega]⟩,e⟩

theorem cert (c : Clock R t d) (safe : k ∉ R.inputs n)
    (prior : ∀ m, m<n → n<m+t → R.value m ≠ k)
    (reach : ∀ j, j<k → (∃ m, m<n ∧ n<m+t ∧ R.value m=j) ∨ j ∈ R.inputs n) :
    R.value n=k := by
  rw [R.value_eq]
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro hi
    rcases (c.moves_iff).mp (mem_of_lt_mex hi) with ⟨m,hm,hn,h⟩ | h
    · exact prior m hm hn h
    exact safe h
  · apply Nat.le_of_not_gt
    intro lo
    exact mex_not_mem _ (c.moves_iff.mpr (reach _ lo))

theorem left_formula (c : Clock R t d)
    (earlier : ∀ x y, x<a → a≤y → y<x+t → R.value x ≠ (y-a)%t)
    (gate : ∀ n, a≤n → n<b → (n-a)%t ∉ R.inputs n) :
    Left R t a b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l h
    apply c.cert (gate n l h)
    · intro m lm gap
      by_cases e : m<a
      · exact earlier m n e l gap
      rw [ih m lm (by omega) (by omega)]
      exact phase_ne (by omega) (by omega)
    · intro j hj
      have ht := c.size
      have g := Nat.mod_lt (n-a) (by omega : 0<t)
      have z := Nat.div_add_mod (n-a) t
      let m := a+(j+t*((n-a)/t))
      have p : a ≤ m := by unfold m;omega
      have q : m < n := by unfold m;omega
      refine .inl ⟨m,q,by unfold m;omega,?_⟩
      rw [ih m q p (by omega)]
      unfold m
      rw [Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem left_tail (c : Clock R t d)
    (left : Left R t (start t d i) (alpha d i)) (lo : 0 < j) (hi : j < t) :
    R.value (alpha d i-j) = if j=1 then 0 else t+1-j := by
  have len := c.widthA i
  rw [left _ (by omega) (by omega)]
  let y := if j=1 then 0 else t+1-j
  have small : y<t := by unfold y;split <;> omega
  refine Eq.trans (b := y%t) ?_ (Nat.mod_eq_of_lt small)
  apply cancel (k := j)
  rw [show alpha d i-j-start t d i+j = alpha d i-start t d i by omega,c.left_end]
  unfold y
  split
  · rw [Nat.zero_add, ‹j=1›, Nat.mod_eq_of_lt c.gt]
  · rw [show t+1-j+j = 1+t by omega, Nat.add_mod_right,Nat.mod_eq_of_lt c.gt]

theorem right_tail (c : Clock R t d)
    (right : Right R t (alpha d i) (beta t d i)) (lo : 0 < j) (hi : j < t) :
    R.value (beta t d i-j) = if j+1=t then t-1 else t-1-j := by
  have len := c.widthB i
  rw [right _ (by omega) (by omega)]
  have e : (beta t d i-j-alpha d i)%t = t-1-j := by
    refine Eq.trans (b := (t-1-j)%t) ?_ (Nat.mod_eq_of_lt (by omega))
    apply cancel (k := j)
    rw [show beta t d i-j-alpha d i+j = beta t d i-alpha d i by omega,
       c.right_end,show t-1-j+j=t-1 by omega,Nat.mod_eq_of_lt (by omega)]
  rw [e]
  unfold swap
  repeat' first | omega | split

theorem right_formula (c : Clock R t d)
    (left : Left R t (start t d i) (alpha d i)) (top : R.value (alpha d i) = t)
    (gate : ∀ n, alpha d i<n → n<beta t d i →
      swap t ((n-alpha d i)%t) ∉ R.inputs n) :
    Right R t (alpha d i) (beta t d i) := by
  let C := alpha d i
  have len := c.widthA i
  have ht := c.size
  have hc : t < C := by unfold C;omega
  change Right R t C _
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l h
    have rem := Nat.mod_lt (n-C) (by omega : 0 < t)
    have kt := swap_lt rem
    apply c.cert (gate n l h)
    · intro m lt gap
      rcases Nat.lt_trichotomy m C with e|e|e
      · have te : R.value m = if C-m=1 then 0 else t+1-(C-m) := by
          have v := c.left_tail (j := C-m) left (by omega) (by omega)
          rw [show alpha d i-(C-m)=m by change C-(C-m)=m;omega] at v
          exact v
        rw [te,Nat.mod_eq_of_lt (by omega : n-C<t)]
        unfold swap
        repeat' first | omega | split
      · rw [e]
        change R.value C ≠ swap t ((n-C)%t)
        have he : R.value C=t := top
        omega
      rw [ih m lt e (by omega)]
      exact swap_ne (Nat.mod_lt _ (by omega)) rem (phase_ne (by omega) (by omega))
    · intro j hj
      change j < swap t ((n-C)%t) at hj
      have hjt : j < t := Nat.lt_trans hj kt
      by_cases large : t ≤ n-C
      · have neq : (n-C)%t ≠ swap t j := by
          intro bad
          rw [bad,swap_swap (by omega)] at hj
          omega
        obtain ⟨r,pos,lt,gap,res⟩ := previous large (swap_lt (show j<t by omega)) neq
        refine .inl ⟨C+r,by omega,by omega,?_⟩
        rw [ih _ (by omega) (by omega) (by omega),Nat.add_sub_cancel_left,res,swap_swap (by omega)]
      rw [Nat.mod_eq_of_lt (by omega : n-C<t)] at hj
      have je : j < n-C ∧ n-C+1 < t := by
        unfold swap at hj
        repeat' first | omega | split at hj
      by_cases z : j=0
      · refine .inl ⟨C-1,by omega,by omega,?_⟩
        rw [z]
        simpa using c.left_tail left (by decide : 0 < 1) c.gt
      refine .inl ⟨C+j,by omega,by omega,?_⟩
      rw [ih _ (by omega) (by omega) (by omega),Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt (by omega)]
      unfold swap
      repeat' first | omega | split

end IMark.Driven.IntervalSteps.Clock
