import IMark.Research.ThirdOrbit

/-!
# Long winning segments are incompatible with a uniform bound

The starting index need not be fixed as the length varies. A putative
bound c converts each sufficiently long segment of wins into a segment
of losses of the same length by doubling and discarding a short prefix.
All subsequent segments have the same length.
-/

namespace IMark.Long.ThirdOrbit

open Tracks

variable {u v x y k H c : Nat}

def Winning (u v x H : Nat) := ∀ k, k < H → value u v (x+k*(u+v)) ≠ 0
def Losing (u v x H : Nat) := ∀ k, k < H → value u v (x+k*(u+v)) = 0

theorem Winning.double (h : Winning u v x H) (g : Game u v) (hx : ¬3 ∣ x)
    (bound : PaperBound u v c) (large : c+2 ≤ H) :
    Losing u v (2*x+(c+1)*(u+v)) H := by
  intro i hi
  apply Classical.byContradiction
  intro notZero
  let n := 2*x+(1+i)*(u+v)
  have last : value u v (n+c*(u+v)) ≠ 0 := by
    unfold n
    rw [Nat.add_assoc,← Nat.add_mul,show 1+i+c=c+1+i by omega,Nat.add_mul (c+1),
      ← Nat.add_assoc]
    exact notZero
  have hn : v ≤ n+1 := by unfold n; rw [Nat.add_mul,Nat.one_mul];omega
  have free (j : Nat) (_ : 0 < j) (hj : j ≤ c) :
      0 ∉ divValues u v (n+j*(u+v)) := by
    unfold n
    rw [Nat.add_assoc,← Nat.add_mul]
    intro block
    rcases gate_cases block with ⟨two,z⟩|⟨three,_⟩
    · let k := 1+i+j
      have he : k%2 = 0 := by
        have t := Nat.mul_mod k (u+v) 2
        rw [g.odd,Nat.mul_one] at t
        unfold k at *
        omega
      have eq : (2*x+k*(u+v))/2 = x+k/2*(u+v) := by
        have t := congrArg (· * (u+v)) (show k = 2*(k/2) by omega)
        rw [Nat.mul_assoc] at t
        omega
      apply h (k/2) (by unfold k;omega)
      rwa [← eq]
    exact g.avoid (x := 2*x) (by omega) _ three
  have clash := track_bound g.pos g.lt bound hn free last
  have le := Nat.le_mul_of_pos_right c (Nat.add_pos_left g.pos v)
  have := g.lt
  omega

theorem Losing.next (h : Losing u v x H) (g : Game u v) :
    Winning u v (x+u) H ∧ Winning u v (x+v) H := by
  constructor
  · intro i hi
    rw [Nat.add_right_comm]
    exact add_u_ne g.pos (h i hi)
  intro i hi
  rw [Nat.add_right_comm]
  exact add_v_ne (Nat.lt_trans g.pos g.lt) (h i hi)

private theorem spread (h : Losing u v x H) (g : Game u v) (hx : ¬3 ∣ x)
    (bound : PaperBound u v c) (large : c+2 ≤ H) (k : Nat) :
    ∃ y, ∀ i, i ≤ k → ¬3 ∣ y+i*(2*(v-u)) ∧ Losing u v (y+i*(2*(v-u))) H := by
  induction k with
  | zero => exact ⟨x,by intro i hi; rw [show i = 0 by omega,Nat.zero_mul,Nat.add_zero];exact ⟨hx,h⟩⟩
  | succ k ih =>
    obtain ⟨y,f⟩ := ih
    refine ⟨2*(y+u)+(c+1)*(u+v),?_⟩
    intro i hi
    obtain ⟨safe,l⟩ := f (i/2) (by omega)
    have ⟨wu,wv⟩ := l.next g
    have du := g.du
    have dv := g.dv
    have lt := g.lt
    let d := 2*(v-u)
    by_cases e : i%2 = 0
    · have t := congrArg (· * d) (show i = 2*(i/2) by omega)
      rw [Nat.mul_assoc] at t
      have eq : 2*(y+u)+(c+1)*(u+v)+i*d = 2*(y+i/2*d+u)+(c+1)*(u+v) := by omega
      rw [eq]
      unfold d
      exact ⟨g.avoid (by omega) _,wu.double g (by omega) bound large⟩
    have t := congrArg (· * d) (show i = 2*(i/2)+1 by omega)
    rw [Nat.succ_mul (2*(i/2)),Nat.mul_assoc] at t
    have eq : 2*(y+u)+(c+1)*(u+v)+i*d = 2*(y+i/2*d+v)+(c+1)*(u+v) := by
      unfold d at *;omega
    rw [eq]
    unfold d
    exact ⟨g.avoid (by omega) _,wv.double g (by omega) bound large⟩

private theorem conflict (g : Game u v) (length : u+v < H)
    (first : Losing u v y H) (last : Losing u v (y+k*(2*(v-u))) H)
    (position : 4*k+1 = u+v ∨ 4*k = u+v+1) : False := by
  have ht : k*(2*(v-u)) + (4*k)*u = (k+k)*(u+v) := by
    rw [show 4*k*u = k*(4*u) by ac_rfl,← Nat.mul_add,
      show 2*(v-u)+4*u = (u+v)+(u+v) by have := g.lt;omega,Nat.mul_add,Nat.add_mul]
  have l := last u (by omega)
  have r := first (k+k) (by omega)
  rcases position with p|p
  · have eq := congrArg (· * u) p
    rw [Nat.succ_mul (4*k),Nat.mul_comm (u+v)] at eq
    apply add_u_ne g.pos r
    rwa [show y+(k+k)*(u+v)+u = y+k*(2*(v-u))+u*(u+v) by omega]
  have eq := congrArg (· * u) p
  rw [Nat.succ_mul (u+v),Nat.mul_comm (u+v)] at eq
  apply add_u_ne g.pos l
  rwa [show y+k*(2*(v-u))+u*(u+v)+u = y+(k+k)*(u+v) by omega]

/-- A finite obstruction. A segment of H wins already rules out every
bound c with c+2 ≤ H, once H exceeds the sum of the steps. -/
theorem Winning.exclude (h : Winning u v x H) (g : Game u v) (hx : ¬3 ∣ x)
    (long : u+v < H) (large : c+2 ≤ H) : ¬ PaperBound u v c := by
  intro bound
  have lost := h.double g hx bound large
  let k := (u+v+1)/4
  obtain ⟨y,f⟩ := spread lost g (g.avoid (by omega) _) bound large k
  have first := (f 0 (Nat.zero_le _)).2
  rw [Nat.zero_mul,Nat.add_zero] at first
  exact conflict g long first (f k (Nat.le_refl _)).2 (by have := g.odd;unfold k;omega)

theorem no_bound (g : Game u v)
    (many : ∀ H : Nat, ∃ x : Nat, ¬3 ∣ x ∧ ∀ k, k < H → value u v (x+k*(u+v)) ≠ 0)
    (c : Nat) : ¬ PaperBound u v c := by
  obtain ⟨x,hx,h⟩ := many (u+v+c+2)
  exact Winning.exclude h g hx (by omega) (by omega)

end IMark.Long.ThirdOrbit
