import IMark.Research.Tracks

/-!
# A single missing nonmultiple-of-three progression obstructs convergence

Both subtractions are multiples of three with odd sum w. On a progression
avoiding multiples of three, only division by two can block propagation.
If a progression is eventually winning, its double is eventually constant.
In the absence of a permanent obstruction, every losing progression
therefore yields two new losing progressions. They cannot all coexist.
-/

namespace IMark.Long.ThirdOrbit

open Tracks

variable {u v x y k a b : Nat}

structure Game (u v : Nat) : Prop where
  pos : 0 < u
  lt : u < v
  du : 3 ∣ u
  dv : 3 ∣ v
  odd : (u+v)%2 = 1

def Lose (u v x : Nat) : Prop :=
  ∃ b, ∀ k, b ≤ k → value u v (x+k*(u+v)) = 0

def Win (u v x : Nat) : Prop :=
  ∃ b, ∀ k, b ≤ k → value u v (x+k*(u+v)) ≠ 0

/-- An all-zero legal seed with a mistake every w steps, at arbitrarily
late starts. -/
def Permanent (u v : Nat) : Prop :=
  ∀ N : Nat, ∃ a, N ≤ a ∧ Legal u v a (guess u v a 0) ∧
    ∀ j, guess u v a 0 (a+(v-1)+j*(u+v)) = 0 ∧ value u v (a+(v-1)+j*(u+v)) ≠ 0

theorem Permanent.no_bound (h : Permanent u v) (hu : 0 < u) (hv : u < v)
    (c : Nat) : ¬ PaperBound u v c := by
  obtain ⟨a,_,legal,miss⟩ := h 0
  intro b
  have le := Nat.le_mul_of_pos_right c (show 0 < u+v by omega)
  have eq := b.tail hu hv legal (real_legal hu hv a) (m := a+(v-1)+c*(u+v)) (by omega)
  exact (miss c).2 (eq.symm.trans (miss c).1)

theorem Game.avoid (g : Game u v) (hx : ¬3 ∣ x) (k : Nat) : ¬3 ∣ x+k*(u+v) := by
  have := Nat.dvd_mul_left_of_dvd (Nat.dvd_add g.du g.dv) k
  omega

private theorem free (g : Game u v) (hx : ¬3 ∣ x)
    (h : ∀ j, b ≤ j → value u v (x+j*(u+v)) ≠ 0) (hk : 2*b ≤ k) :
    0 ∉ divValues u v (2*x+k*(u+v)) := by
  intro hit
  rcases gate_cases hit with ⟨two,hz⟩ | ⟨three,_⟩
  · have hl : k%2 = 0 := by
      have eq := Nat.mul_mod k (u+v) 2
      rw [g.odd,Nat.mul_one] at eq
      omega
    have eq : (2*x+k*(u+v))/2 = x+k/2*(u+v) := by
      have t := Nat.mul_le_mul_right (u+v) (show k ≤ 2*(k/2) by omega)
      have t' := Nat.mul_le_mul_right (u+v) (show 2*(k/2) ≤ k by omega)
      rw [Nat.mul_assoc] at t t'
      omega
    exact h _ (by omega : b ≤ k/2) (eq ▸ hz)
  exact g.avoid (x := 2*x) (by omega) k three

theorem Win.double (h : Win u v x) (g : Game u v) (hx : ¬3 ∣ x) :
    Lose u v (2*x) ∨ Win u v (2*x) := by
  obtain ⟨b,hb⟩ := h
  by_cases hit : ∃ j, 2*b ≤ j ∧ value u v (2*x+j*(u+v)) = 0
  · obtain ⟨j,hj,z⟩ := hit
    refine .inl ⟨j,?_⟩
    intro k hk
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction t with
    | zero => exact z
    | succ t ih =>
      have safe := free g hx hb (k := j+t.succ) (by omega)
      rw [Nat.add_succ,Nat.succ_mul (j+t),← Nat.add_assoc] at safe ⊢
      exact (real_step g.pos g.lt ih).2.2.mpr safe
  exact .inr ⟨2*b,fun k hk z => hit ⟨k,hk,z⟩⟩

theorem Win.permanent (h : Win u v x) (g : Game u v) (hx : ¬3 ∣ x)
    (d : Win u v (2*x)) : Permanent u v := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨r,hr⟩ := d
  intro N
  let t := 2*b+r+N+v
  let n := 2*x+t*(u+v)
  let a := n+1-v
  have high : v+N ≤ n := by
    have := Nat.le_mul_of_pos_right t (show 0 < u+v from Nat.add_pos_left g.pos v)
    unfold n t at *
    omega
  have eq : a+(v-1) = n := by have := g.lt; unfold a;omega
  have legal : Legal u v a (guess u v a 0) := by
    constructor
    · intro m hm
      rw [guess,ite_eq_left ⟨g.pos,g.lt,hm⟩]
    · intro m _ hm
      rw [guess,ite_eq_right (by omega)]
      exact Nat.zero_le _
  refine ⟨a,by unfold a;omega,legal,?_⟩
  intro j
  rw [eq]
  have add (i : Nat) : n+i*(u+v) = 2*x+(t+i)*(u+v) := by
    rw [Nat.add_mul,← Nat.add_assoc]
  refine ⟨?_,by rw [add]; exact hr _ (by unfold t;omega)⟩
  have z : guess u v a 0 n = 0 := by rw [guess,ite_eq_right (by unfold a;omega)]
  apply propagate g.pos g.lt legal.1 (by have := g.pos; unfold a;omega) z
  intro i _ _
  rw [add]
  exact free g hx hb (by unfold t;omega)

theorem Lose.right (h : Lose u v x) (g : Game u v) :
    Win u v (x+u) ∧ Win u v (x+v) := by
  obtain ⟨b,hb⟩ := h
  constructor
  · exact ⟨b,fun k hk => by rw [Nat.add_right_comm]; exact add_u_ne g.pos (hb k hk)⟩
  exact ⟨b,fun k hk => by rw [Nat.add_right_comm]; exact add_v_ne (Nat.lt_trans g.pos g.lt) (hb k hk)⟩

theorem Lose.shift (h : Lose u v x) (k : Nat) : Lose u v (x+k*(u+v)) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  intro i hi
  rw [Nat.add_assoc,← Nat.add_mul]
  exact hb _ (by omega)

theorem Lose.not_win (h : Lose u v x) (w : Win u v x) : False := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨a,ha⟩ := w
  exact ha (a+b) (by omega) (hb _ (by omega))

private theorem forced (g : Game u v) (no : ¬ Permanent u v)
    (hx : ¬3 ∣ x) (h : Win u v x) : Lose u v (2*x) := by
  rcases h.double g hx with ok | w
  · exact ok
  exact False.elim (no (h.permanent g hx w))

/-- At depth k, the two branches actually yield at least k+1
consecutive terms of a progression of difference 2(v-u). -/
private theorem spread (g : Game u v) (no : ¬ Permanent u v)
    (hx : ¬3 ∣ x) (h : Lose u v x) (k : Nat) :
    ∃ y, ∀ i, i ≤ k → ¬3 ∣ y+i*(2*(v-u)) ∧ Lose u v (y+i*(2*(v-u))) := by
  induction k with
  | zero => exact ⟨x,by intro i hi; rw [show i = 0 by omega,Nat.zero_mul,Nat.add_zero];exact ⟨hx,h⟩⟩
  | succ k ih =>
    obtain ⟨y,f⟩ := ih
    refine ⟨2*(y+u),?_⟩
    intro i hi
    obtain ⟨safe,l⟩ := f (i/2) (by omega)
    have ⟨wu,wv⟩ := l.right g
    have du := g.du
    have dv := g.dv
    have lt := g.lt
    let d := 2*(v-u)
    by_cases e : i%2 = 0
    · have t := congrArg (· * d) (show i = 2*(i/2) by omega)
      rw [Nat.mul_assoc] at t
      have eq : 2*(y+u)+i*d = 2*(y+i/2*d+u) := by omega
      rw [eq]
      unfold d
      exact ⟨by omega,forced g no (by omega) wu⟩
    have t := congrArg (· * d) (show i = 2*(i/2)+1 by omega)
    rw [Nat.succ_mul (2*(i/2)),Nat.mul_assoc] at t
    have eq : 2*(y+u)+i*d = 2*(y+i/2*d+v) := by unfold d at *;omega
    rw [eq]
    unfold d
    exact ⟨by omega,forced g no (by omega) wv⟩

private theorem conflict (g : Game u v)
    (first : Lose u v y) (last : Lose u v (y+k*(2*(v-u))))
    (position : 4*k+1 = u+v ∨ 4*k = u+v+1) : False := by
  have ht : k*(2*(v-u)) + (4*k)*u = (k+k)*(u+v) := by
    rw [show 4*k*u = k*(4*u) by ac_rfl,← Nat.mul_add,
      show 2*(v-u)+4*u = (u+v)+(u+v) by have := g.lt;omega,Nat.mul_add,Nat.add_mul]
  have l := last.shift u
  have r := first.shift (k+k)
  rcases position with p|p
  · have eq := congrArg (· * u) p
    rw [Nat.succ_mul (4*k),Nat.mul_comm (u+v)] at eq
    have e : y+k*(2*(v-u))+u*(u+v) = y+(k+k)*(u+v)+u := by omega
    rw [e] at l
    exact l.not_win (r.right g).1
  have eq := congrArg (· * u) p
  rw [Nat.succ_mul (u+v),Nat.mul_comm (u+v)] at eq
  have e : y+(k+k)*(u+v) = y+k*(2*(v-u))+u*(u+v)+u := by omega
  rw [e] at r
  exact r.not_win (l.right g).1

/-- Eventual constancy of even one column forces permanent errors.
Since the sum is odd, four has an inverse modulo the sum. -/
theorem Lose.permanent (h : Lose u v x) (g : Game u v) (hx : ¬3 ∣ x) :
    Permanent u v := by
  apply Classical.byContradiction
  intro no
  let k := (u+v+1)/4
  obtain ⟨y,f⟩ := spread g no hx h k
  have first := (f 0 (Nat.zero_le _)).2
  rw [Nat.zero_mul,Nat.add_zero] at first
  exact conflict g first (f k (Nat.le_refl _)).2 (by have := g.odd; unfold k;omega)

theorem Win.obstruction (h : Win u v x) (g : Game u v) (hx : ¬3 ∣ x) :
    Permanent u v := by
  rcases h.double g hx with l | w
  · exact l.permanent g (by omega)
  exact h.permanent g hx w

theorem both (g : Game u v) (hx : ¬3 ∣ x) (hc : PaperBound u v a) (N : Nat) :
    (∃ j, N ≤ j ∧ value u v (x+j*(u+v)) = 0) ∧
    (∃ j, N ≤ j ∧ value u v (x+j*(u+v)) ≠ 0) := by
  constructor
  · apply Classical.byContradiction
    intro no
    have h : Win u v x := ⟨N,fun j hj z => no ⟨j,hj,z⟩⟩
    exact (h.obstruction g hx).no_bound g.pos g.lt _ hc
  apply Classical.byContradiction
  intro no
  have h : Lose u v x := ⟨N,fun j hj => Classical.byContradiction fun ne => no ⟨j,hj,ne⟩⟩
  exact (h.permanent g hx).no_bound g.pos g.lt _ hc

end IMark.Long.ThirdOrbit
