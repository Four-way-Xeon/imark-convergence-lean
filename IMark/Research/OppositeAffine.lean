import IMark.Research.OppositeCritical

/-!
# Propagating nonzeros on the exceptional row

A zero at 18(n+p) forces a zero at n, for either reduced step p
and every sufficiently large n congruent to six modulo twelve.
Conversely a nonzero at one such n rules out all later zeros on
its progression. This gives a finite residue-closure argument.
-/

namespace IMark.Long.Opposite

open Tracks

variable {A x y k h n m p r : Nat}

def Miss (A x y k h r : Nat) :=
  ∃ n, cut A x y k ≤ n ∧ n%12 = 6 ∧ n%h = r%h ∧ ¬Z A x y n

namespace Game

theorem avoid (g : Game A x y k h) (pos : 0 < n) (d : m=2 ∨ m=3)
    (z : Z A x y (m*n)) : ¬Z A x y n := by
  unfold Z at *
  rw [Nat.mul_left_comm] at z
  exact quotient_ne d (Nat.mul_pos g.size pos) z

private theorem force_third (g : Game A x y k h) (large : y ≤ n)
    (odd : ¬2 ∣ n) (third : 3 ∣ n) (win : ¬Z A x y n)
    (l : ¬Z A x y (n-x)) (r : ¬Z A x y (n-y)) : Z A x y (n/3) := by
  have gate : 0 ∈ divValues (A*x) (A*y) (A*n) := Classical.byContradiction fun clear =>
    win ((g.zero large).mpr ⟨l,r,clear⟩)
  rcases gate_cases gate with ⟨d,_⟩|⟨_,hit⟩
  · exact False.elim (g.odds odd d)
  unfold Z
  rwa [Nat.mul_div_assoc _ third] at hit

theorem affine (g : Game A x y k h) (late : cut A x y k ≤ n)
    (row : n%12 = 6) (pick : p=x ∨ p=y) (hit : Z A x y (18*(n+p))) : Z A x y n := by
  have := g.facts
  unfold cut at late
  let m := 9*(n+p)
  have no : ¬Z A x y m :=
    g.avoid (by unfold m; omega) (.inl rfl) (by rwa [show 2*m = 18*(n+p) by unfold m; omega])
  have lower : Z A x y (m/3) := by
    apply g.force_third (by unfold m; omega) (by unfold m; omega) (by unfold m; omega) no
    · exact g.no_two (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
    exact g.no_two (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
  rw [show m/3=3*(n+p) by unfold m;omega] at lower
  have stop := g.avoid (by omega) (.inr rfl) lower
  rcases g.cause (by omega) (by omega) (by omega) stop with left|right
  · rcases pick with rfl|rfl
    · simpa using left
    exact False.elim (g.no_two (by omega) (by omega) (by omega) left)
  rcases pick with rfl|rfl
  · exact False.elim (g.no_two (by omega) (by omega) (by omega) right)
  simpa using right

theorem seed (g : Game A x y k h) : ∃ n, Miss A x y k h n := by
  let n := 12*cut A x y k+6
  by_cases z : Z A x y n
  · exact ⟨3*n,3*n,by unfold n; omega,by unfold n; omega,rfl,
      fun w => g.avoid (by unfold n;omega) (.inr rfl) w z⟩
  exact ⟨n,n,by unfold n;omega,by unfold n;omega,rfl,z⟩

theorem spread (g : Game A x y k h) (pick : p=x ∨ p=y) (bad : Miss A x y k h r) :
    Miss A x y k h (18*(r+p)) := by
  obtain ⟨n,l,e,res,w⟩ := bad
  refine ⟨18*(n+p),by omega,by have := g.facts;omega,?_,
    fun z => w (g.affine l e pick z)⟩
  rw [Nat.mul_mod,Nat.mul_mod 18 (r+p),Nat.add_mod_eq_add_mod_right p res]

theorem quiet (g : Game A x y k h) (cop : Nat.Coprime h 12)
    (bad : Miss A x y k h r) :
    ∃ B, ∀ n, B ≤ n → n%12 = 6 → n%h = r%h → ¬Z A x y n := by
  obtain ⟨q,late,eq,res,win⟩ := bad
  have progress (i : Nat) : ¬Z A x y (q+12*h*i) := by
    induction i with
    | zero => simpa using win
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      intro hit
      have e : 12*h*i = 12*(h*i) := Nat.mul_assoc _ _ _
      have old := g.retreat (by omega) (by omega) hit
      rw [Nat.add_sub_cancel] at old
      exact ih old
  refine ⟨q,?_⟩
  intro n le rem col
  have dh : h ∣ n-q :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (col.trans res.symm))
  obtain ⟨i,ei⟩ := cop.symm.mul_dvd_of_dvd_of_dvd (show 12 ∣ n-q by omega) dh
  rw [show n = q+12*h*i by omega]
  exact progress i

theorem dry (g : Game A x y k h) (cop : Nat.Coprime h 12)
    (all : ∀ r, Miss A x y k h r) :
    ∃ B, ∀ n, B ≤ n → 2 ∣ n → ¬Z A x y n := by
  have finite (i : Nat) : ∃ B, ∀ n, B ≤ n → n%12 = 6 → n%h < i → ¬Z A x y n := by
    induction i with
    | zero => exact ⟨0,by omega⟩
    | succ i ih =>
      obtain ⟨L,first⟩ := ih
      obtain ⟨R,last⟩ := g.quiet cop (all i)
      refine ⟨L+R,?_⟩
      intro n l e small
      by_cases early : n%h < i
      · exact first n (by omega) e early
      have a : n%h = i := by omega
      exact last n (by omega) e (by rw [← a,Nat.mod_mod])
  obtain ⟨B,none⟩ := finite h
  refine ⟨B+2*y+cut A x y k,?_⟩
  intro n large two z
  obtain ⟨q,l,_,e,t⟩ := g.critical (by omega) two z
  have := g.facts
  exact none q (by omega) e (Nat.mod_lt _ (by omega)) t

end Game
end IMark.Long.Opposite
