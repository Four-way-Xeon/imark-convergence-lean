import IMark.Research.SmoothPrefix
import IMark.Research.ComplexityAutomatic

/-!
# Smooth grids and finite digit automata

For a finite congruence on positive prefixes, the binary relation
of reachability by a suffix of length n repeats at two lengths.
A suffix can be shortened at the end of any longer word, so a whole
arithmetic progression of lengths may be replaced by one fixed length.

A set which contains arbitrarily large smooth rectangles and whose
membership depends only on a prefix class is consequently syndetic.
The length bound depends on the congruence, and is simultaneous for
all such sets.
-/

namespace IMark.Long.SmoothPrefix

open Complexity

variable {b N x y i j k m d : Nat} {f : Nat → Nat}

structure Code (b : Nat) where
  size : Nat
  key : Nat → Nat
  small : ∀ x, key x < size
  append : ∀ x y, 0 < x → 0 < y → key x = key y →
    ∀ k t, t < b^k → key (b^k*x+t) = key (b^k*y+t)

/-- Infinitely many rows of a finite Boolean table have the same pattern. -/
theorem thin (F : Nat → Nat → Prop) (w : Nat) :
    ∃ P : Nat → Prop, (∀ a, ∃ i, a ≤ i ∧ P i) ∧
      ∀ i j, P i → P j → ∀ z, z < w → (F i z ↔ F j z) := by
  induction w with
  | zero => exact ⟨fun _ => True,fun a => ⟨a,Nat.le_refl _,trivial⟩,by intros; omega⟩
  | succ w ih =>
    obtain ⟨P,large,same⟩ := ih
    by_cases h : ∀ a, ∃ i, a ≤ i ∧ P i ∧ F i w
    · refine ⟨fun i => P i ∧ F i w,h,?_⟩
      intro i j hi hj z hz
      by_cases e : z = w
      · subst z; exact iff_of_true hi.2 hj.2
      exact same i j hi.1 hj.1 z (by omega)
    obtain ⟨a,bad⟩ := Classical.not_forall.mp h
    refine ⟨fun i => P i ∧ ¬ F i w,?_,?_⟩
    · intro n
      obtain ⟨i,hi,yes⟩ := large (n+a)
      exact ⟨i,by omega,yes,fun e => bad ⟨i,by omega,yes,e⟩⟩
    intro i j hi hj z hz
    by_cases e : z = w
    · subst z; exact iff_of_false hi.2 hj.2
    exact same i j hi.1 hj.1 z (by omega)

namespace Code

variable (C : Code b) (hb : 1 < b)

private def reaches (k a c : Nat) :=
  ∃ x t, 0 < x ∧ C.key x = a ∧ t < b^k ∧ C.key (b^k*x+t) = c

private theorem repeat_length :
    ∃ L E, 0 < E ∧ ∀ a c, a < C.size → c < C.size →
      (C.reaches L a c ↔ C.reaches (L+E) a c) := by
  let F := fun n z => C.reaches n (z%C.size) (z/C.size)
  obtain ⟨P,big,eq⟩ := thin F (C.size*C.size)
  obtain ⟨i,_,hi⟩ := big 1
  obtain ⟨j,lt,hj⟩ := big (i+1)
  refine ⟨i,j-i,by omega,?_⟩
  intro a c ha hc
  have e := eq i j hi hj (a+C.size*c) (pair_lt ha hc)
  unfold F at e
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by omega : 0 < C.size),Nat.div_eq_of_lt ha,Nat.zero_add] at e
  rwa [Nat.add_sub_of_le (by omega : i ≤ j)]

private theorem shorten {L E : Nat}
    (step : ∀ a c, a < C.size → c < C.size →
      (C.reaches L a c ↔ C.reaches (L+E) a c))
    (hp : 0 < x) (t : Nat) (ht : t < b^(L+E)) :
    ∃ s, s < b^L ∧ C.key (b^L*x+s) = C.key (b^(L+E)*x+t) := by
  have reach : C.reaches (L+E) (C.key x) (C.key (b^(L+E)*x+t)) := ⟨x,t,hp,rfl,ht,rfl⟩
  obtain ⟨y,s,hy,hkey,hs,hit⟩ := (step _ _ (C.small _) (C.small _)).mpr reach
  exact ⟨s,hs,(C.append x y hp hy hkey.symm L s hs).trans hit⟩

include hb

private theorem shorten_last {L E : Nat}
    (step : ∀ a c, a < C.size → c < C.size →
      (C.reaches L a c ↔ C.reaches (L+E) a c))
    (hp : 0 < x) (k t : Nat) (ht : t < b^(k+(L+E))) :
    ∃ s, s < b^(k+L) ∧ C.key (b^(k+L)*x+s) = C.key (b^(k+(L+E))*x+t) := by
  let B := b^(L+E)
  have pos : 0 < B := Nat.pow_pos (by omega)
  have lt : t/B < b^k := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.pow_add] at ht)
  have high : 0 < b^k*x+t/B := Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (by omega)) hp) _
  obtain ⟨s,hs,eq⟩ := C.shorten step high _ (Nat.mod_lt t pos)
  refine ⟨b^L*(t/B)+s,?_,?_⟩
  · rw [Nat.pow_add,Nat.mul_comm (b^k) (b^L),Nat.add_comm]
    exact pair_lt hs lt
  have small : b^(k+L)*x+(b^L*(t/B)+s) = b^L*(b^k*x+t/B)+s := by
    rw [Nat.pow_add,Nat.mul_add]; ac_rfl
  have big : b^(k+(L+E))*x+t = B*(b^k*x+t/B)+t%B := by
    rw [Nat.pow_add,Nat.mul_add,Nat.add_assoc,Nat.div_add_mod]
    unfold B
    ac_rfl
  rw [small,big]
  exact eq

/-- Every sufficiently chosen arithmetic progression of suffix lengths
can be reduced to the same length L. -/
theorem compress :
    ∃ L E, 0 < E ∧ ∀ x, 0 < x → ∀ k t, t < b^(L+E*k) →
      ∃ s, s < b^L ∧ C.key (b^L*x+s) = C.key (b^(L+E*k)*x+t) := by
  obtain ⟨L,E,pos,step⟩ := C.repeat_length
  refine ⟨L,E,pos,?_⟩
  intro p hp k
  induction k with
  | zero => intro t ht; exact ⟨t,ht,rfl⟩
  | succ k ih =>
    intro t ht
    rw [Nat.mul_succ,show L+(E*k+E) = E*k+(L+E) by omega] at ht ⊢
    obtain ⟨s,hs,eq⟩ := C.shorten_last hb step hp _ t ht
    rw [Nat.add_comm (E*k) L] at hs eq
    obtain ⟨r,hr,e⟩ := ih s hs
    exact ⟨r,hr,e.trans eq⟩

/-- The same suffix length works for every choice of accepting states,
as long as the accepted numbers contain arbitrary smooth rectangles. -/
theorem hit :
    ∃ L, ∀ P : Nat → Prop, (∀ x y, 0 < x → 0 < y → C.key x = C.key y → P y → P x) →
    (∀ D A, ∃ x, A < x ∧ ∀ i j, i ≤ D → j ≤ D → P (2^i*3^j*x)) →
    ∀ p, 0 < p → ∃ s, s < b^L ∧ P (b^L*p+s) := by
  obtain ⟨L,E,he,reduce⟩ := C.compress hb
  refine ⟨L,?_⟩
  intro P closed rich p hp
  have hL : 0 < b^L := Nat.pow_pos (by omega)
  have hE : 1 < b^E := Nat.pow_lt_pow_right hb he
  obtain ⟨D,reach⟩ := cover hE (Nat.mul_pos hp hL)
  obtain ⟨x,hx,square⟩ := rich D (p*b^L)
  obtain ⟨i,j,k,hi,hj,lo,up⟩ := reach x (by omega)
  let y := 2^i*3^j*x
  have good : P y := square _ _ hi hj
  have low : b^(L+E*k)*p ≤ y := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) lo
  have high : y < b^(L+E*k)*p+b^(L+E*k) := by
    rw [Nat.pow_add,Nat.pow_mul]
    have e := Nat.mul_le_mul_right ((b^E)^k) (show p*b^L+1 ≤ (p+1)*b^L by rw [Nat.succ_mul]; omega)
    apply Nat.lt_of_lt_of_le up
    apply Nat.le_trans e
    rw [Nat.succ_mul,Nat.add_mul]
    exact Nat.le_of_eq (by ac_rfl)
  obtain ⟨s,hs,eq⟩ := reduce p hp k (y-b^(L+E*k)*p) (by omega)
  rw [Nat.add_sub_of_le low] at eq
  have big := Nat.mul_pos hL hp
  have pos : 0 < y := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (by omega)
  exact ⟨s,hs,closed _ _ (by omega) pos eq good⟩

end Code

end IMark.Long.SmoothPrefix
