import IMark.Research.RayOneLetters
import IMark.Research.ComplexityAutomatic

/-!
# Direct verification of the twelve-state value machine

A block of d consecutive heaps has a division option only on its first
heap. The initial two positions are treated separately. Every later
position is checked by the mex equation with its two predecessors.
-/

namespace IMark.Driven.OneModThree

variable {k n i : Nat}

def score (k n : Nat) := out (letter k n)

private theorem finish_pair (k : Nat) (s : Letter) :
    4*out (child s (d k-2))+out (child s (d k-1))=finish s := by
  by_cases small : k=0
  · subst k;rfl
  have a : slot (d k-2) = slot 5 := by
    apply Fin.ext
    change (if 4+3*k-2<4 then 4+3*k-2 else 4+(4+3*k-2-4)%3)=5
    split <;> omega
  have b : slot (d k-1) = slot 6 := by
    apply Fin.ext
    change (if 4+3*k-1<4 then 4+3*k-1 else 4+(4+3*k-1-4)%3)=6
    split <;> omega
  have e : ∀ t : Letter, 4*out (child t 5)+out (child t 6)=finish t := by decide +kernel
  unfold child
  rw [a,b]
  exact e s

private theorem across (h : 0 < n) :
    score k (d k*n-2)=(before (letter k n))/4 ∧
    score k (d k*n-1)=(before (letter k n))%4 := by
  cases n with
  | zero => omega
  | succ n =>
    have hd := large k
    have small : ∀ s : Letter, out s < 4 := by decide +kernel
    unfold score
    rw [Nat.mul_succ,show d k*n+d k-2=d k*n+(d k-2) by omega,
      show d k*n+d k-1=d k*n+(d k-1) by omega,
      at_digit _ (by omega),at_digit _ (by omega),
      ← adjacent k n,← finish_pair k]
    have := small (child (letter k n) (d k-1))
    omega

private def left (s : Letter) (i : Nat) :=
  if i=0 then before s/4 else if i=1 then before s%4 else out (child s (i-2))

private def right (s : Letter) (i : Nat) :=
  if i=0 then before s%4 else out (child s (i-1))

private theorem local_rule (s : Letter) (i : Nat) (h : s ≠ 0 ∨ 2 ≤ i) :
    out (child s i)=mex ([left s i,right s i] ++ if i=0 then [out s] else []) := by
  have check : ∀ t : Letter, ∀ j : Fin 10, t ≠ 0 ∨ 2 ≤ j.val →
      out (child t j.val) = mex ([left t j.val,right t j.val] ++
        if j.val=0 then [out t] else []) := by decide +kernel
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < 10
    · exact check s ⟨_,small⟩ h
    have old := ih (i-3) (by omega) (by omega)
    simp only [left,right,ite_eq_right (show i-3 ≠ 0 by omega),
      ite_eq_right (show i-3 ≠ 1 by omega)] at old
    simp only [left,right,ite_eq_right (show i ≠ 0 by omega),
      ite_eq_right (show i ≠ 1 by omega)]
    rw [← child_add s (i := i-3) (by omega),← child_add s (i := i-3-2) (by omega),
      ← child_add s (i := i-3-1) (by omega),
      show i-3+3=i by omega,show i-3-2+3=i-2 by omega,show i-3-1+3=i-1 by omega] at old
    exact old

private theorem predecessors (hi : i < d k) (h : 2 ≤ d k*n+i) :
    score k (d k*n+i-2) = left (letter k n) i ∧
    score k (d k*n+i-1) = right (letter k n) i := by
  by_cases z : i=0
  · subst i
    exact across (by by_cases e : n=0; · rw [e,Nat.mul_zero] at h; omega
                     omega)
  by_cases one : i=1
  · subst i
    have pos : 0 < n := by
      by_cases e : n=0
      · rw [e,Nat.mul_zero] at h;omega
      omega
    have a := (across (k := k) pos).2
    rw [show d k*n+1-2=d k*n-1 by omega,a,show d k*n+1-1=d k*n+0 by omega]
    unfold score
    rw [at_digit _ (by omega)]
    exact ⟨rfl,rfl⟩
  unfold score left right
  rw [ite_eq_right z,ite_eq_right one,ite_eq_right z,
    show d k*n+i-2=d k*n+(i-2) by omega,show d k*n+i-1=d k*n+(i-1) by omega,
    at_digit _ (by omega),at_digit _ (by omega)]
  exact ⟨rfl,rfl⟩

theorem inputs (hi : i < d k) (h : 0 < d k*n+i) :
    (game k).inputs (d k*n+i) = if i=0 then [(game k).value n] else [] := by
  have hd := large k
  have div : (d k*n+i)/d k = n := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,Nat.zero_add]
  have rem : d k ∣ d k*n+i ↔ i=0 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  unfold Rules.inputs
  change (divisions [d k] (d k*n+i)).map _=_
  by_cases z : i=0
  · rw [ite_eq_left z,divisions,List.filterMap_cons,ite_eq_left ⟨by omega,h,rem.mpr z⟩,div]
    rfl
  simp [divisions,rem,z]

theorem correct (k n : Nat) : (game k).value n=score k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hd := large k
    by_cases tiny : n < 2
    · have zeroValue : (game k).value 0=0 := by
        rw [Rules.value_eq,mex_eq_zero_iff]
        simp [game,Rules.moves,divisions]
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
      · rw [zeroValue,score,zero];rfl
      have o : letter k 1 = 1 := by
        have t := at_digit (k := k) 0 (show 1 < d k by omega)
        rw [Nat.mul_zero,Nat.zero_add,zero] at t
        exact t
      have mv : (game k).moves 1=[0] := by simp [Rules.moves,game,divisions];omega
      rw [Rules.value_eq,mv,List.map_cons,zeroValue,score,o]
      rfl
    let q := n/d k
    let r := n%d k
    have small : r < d k := Nat.mod_lt _ (by omega)
    have e : d k*q+r=n := Nat.div_add_mod _ _
    have short : q < n := Nat.div_lt_self (by omega) (by omega)
    have here : letter k n = child (letter k q) r := e ▸ at_digit q small
    have pos : letter k q ≠ 0 ∨ 2 ≤ r := by
      by_cases z : q=0
      · rw [z,Nat.mul_zero] at e;omega
      exact .inl (positive (Nat.pos_of_ne_zero z))
    have inp := inputs (n := q) small (by omega)
    rw [e,ih q short] at inp
    have prev := predecessors (n := q) small (by omega)
    rw [e] at prev
    rw [((game k).true_legal 0).1 n (by change 0+2 ≤ n;omega)]
    change mex ([(game k).value (n-2),(game k).value (n-1)] ++ (game k).inputs n)=_
    rw [ih _ (by omega),ih _ (by omega),prev.1,prev.2,inp]
    unfold score
    rw [here]
    exact (local_rule _ _ pos).symm

open IMark.Long.Complexity

def machine (k : Nat) : DigitMachine (d k) 12 (game k).value where
  state := letter k
  step s j := child s j.val
  read := out
  update n _ j := at_digit n j.isLt
  correct n _ := correct k n

theorem automatic (k : Nat) : Automatic (d k) (game k).value := ⟨12,⟨machine k⟩⟩

end IMark.Driven.OneModThree
