import IMark.Research.IntervalStride

/-!
# A phase loses one place per generation

Suppose lower scores have synchronized and f predicts j in a left
block with true score g>j. During that generation it either meets
a true j or arrives in the next left block on score g−1.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d i n m j g k a b u : Nat} {f : Nat → Nat}

theorem through_left (c : Clock R t d) (h : Layer R f a b j)
    (high : b ≤ n) (eq : f n=j) (lo : start t d i ≤ n) (hi : n<alpha d i)
    (ph : (n-start t d i)%t=g) (gt : j<g) (cap : alpha d i ≤ u) :
    Hit R f b u j ∨ (b ≤ alpha d i+(g-1) ∧ f (alpha d i+(g-1))=j) := by
  have ht := c.size
  have w := c.widthA i
  have sm := Nat.mod_lt (n-start t d i) (by omega : 0<t)
  have last := c.left_last i (by omega : 0<g) (by omega)
  have le : n ≤ alpha d i+g-(t+1) := by
    by_cases e : alpha d i+g-(t+1)<n
    · exact False.elim (phase_ne (by omega : alpha d i+g-(t+1)-start t d i<n-start t d i)
        (by omega) (last.trans ph.symm))
    omega
  have st := c.stride h high eq lo ph le last (by omega : alpha d i+g-(t+1)+1≤u)
  have prev : Hit R f b u j ∨ f (alpha d i+g-(t+1))=j := by
    apply st
    intro x l r e
    refine ⟨?_,c.left_gate (by omega) (by omega) e gt⟩
    rw [(c.pattern i).left _ (by omega) (by omega),e]
    omega
  rcases prev with p|p
  · exact .inl p
  refine .inr ⟨by omega,c.advance h (by omega) p (by omega) ?_ ?_⟩
  · by_cases one : g=1
    · rw [one,Nat.sub_self,Nat.add_zero,(c.pattern i).top];omega
    have w' := c.widthB i
    rw [(c.pattern i).right _ (by omega) (by omega),Nat.add_sub_cancel_left,
      Nat.mod_eq_of_lt (by omega)]
    exact right_score gt (by omega)
  · by_cases one : g=1
    · rw [one,Nat.sub_self,Nat.add_zero,
        c.alpha_input (c.before i) (c.pattern i).left];omega
    exact c.bare (div_alpha d i) (by omega) (by omega)

theorem through_right (c : Clock R t d) (h : Layer R f a b j)
    (high : b ≤ alpha d (i+1)+(g-1)) (eq : f (alpha d (i+1)+(g-1))=j)
    (gt : j<g) (sm : g<t) (cap : beta t d (i+1) ≤ u) :
    Hit R f b u j ∨ (b ≤ beta t d (i+1)+g ∧ f (beta t d (i+1)+g)=j) := by
  have w := c.widthB (i+1)
  have last := c.right_last (i+1) (by omega : 0<g) sm
  have ph : (alpha d (i+1)+(g-1)-alpha d (i+1))%t=g-1 := by
    rw [Nat.add_sub_cancel_left,Nat.mod_eq_of_lt (by omega)]
  have prev : Hit R f b u j ∨ f (beta t d (i+1)+g-t)=j := by
    apply c.stride h high eq (by omega) ph (by omega) last (by omega)
    intro x l r e
    refine ⟨?_,c.right_gate (by omega) (by omega) e gt sm⟩
    rw [(c.pattern (i+1)).right _ (by omega) (by omega),e]
    exact right_score gt sm
  rcases prev with p|p
  · exact .inl p
  refine .inr ⟨by omega,c.advance h (by omega) p (by omega) ?_
    (c.bare (div_beta t d (i+1)) (by omega) (by omega))⟩
  have next := c.widthA (i+1+1)
  rw [start] at next
  rw [(c.pattern (i+1+1)).left _ (by rw [start];omega) (by omega),start,
    show beta t d (i+1)+g-(beta t d (i+1)+1)=g-1 by omega,Nat.mod_eq_of_lt (by omega)]
  omega

theorem monotone (c : Clock R t d) (le : i ≤ k) :
    start t d i ≤ start t d k := by
  induction k with
  | zero => rw [show i=0 by omega];omega
  | succ k ih =>
    by_cases eq : i=k+1
    · rw [eq];omega
    have := ih (by omega)
    have := c.grows k
    omega

/-- A wrong phase can cross at most g−j more boundary pairs. -/
theorem descent (c : Clock R t d) (h : Layer R f a b j)
    (high : b ≤ n) (eq : f n=j)
    (lo : start t d (i+1) ≤ n) (hi : n<alpha d (i+1))
    (ph : (n-start t d (i+1))%t=g) (ge : j≤g)
    (cap : start t d (i+1+(g-j)+1) ≤ u) : Hit R f b u j := by
  induction g generalizing i n with
  | zero =>
    have v := (c.pattern (i+1)).left n lo hi
    have r := c.widthB (i+1)
    rw [show 0-j=0 by omega,Nat.add_zero,start] at cap
    exact ⟨n,high,by omega,eq,by omega⟩
  | succ g ih =>
    have up := c.monotone (show i+1+1≤i+1+(g+1-j)+1 by omega)
    rw [start] at up
    have r := c.widthB (i+1)
    by_cases e : j=g+1
    · exact ⟨n,high,by omega,eq,((c.pattern (i+1)).left n lo hi).trans (ph.trans e.symm)⟩
    have sm := Nat.mod_lt (n-start t d (i+1)) (by have := c.size; omega : 0<t)
    rcases c.through_left h high eq lo hi ph (by omega) (by omega : alpha d (i+1)≤u)
      with p|⟨large,v⟩
    · exact p
    rcases c.through_right h large v (by omega) (by omega) (by omega : beta t d (i+1)≤u)
      with p|⟨large',w⟩
    · exact p
    have next := c.widthA (i+1+1)
    rw [start] at next
    apply ih (i:=i+1) large' w (by rw [start];omega) (by omega) _ (by omega)
    · rw [show i+1+1+(g-j)+1=i+1+(g+1-j)+1 by omega];exact cap
    rw [start,show beta t d (i+1)+(g+1)-(beta t d (i+1)+1)=g by omega,
      Nat.mod_eq_of_lt (by omega)]

end IMark.Driven.IntervalSteps.Clock
