import IMark.Research.EvenGrowth
import IMark.Research.SumSix

/-!
# No uniform bound when the two even steps have different 2-adic orders

Taking a successor multiplies distances by three. The two choices
supply digits zero and one, hence differences of paths supply the three
balanced ternary digits. This recovers every desired difference.
-/

namespace IMark.Long.EvenOrbit

variable {u v x H c a b k t : Nat}

private theorem advance (h : Full u v x H) (g : Game u v) (hc : PaperBound u v c)
    (hl : c+2 ≤ H) :
    Full u v (3*(x+u)+(c+1)*(u+v)) H ∧ Full u v (3*(x+v)+(c+1)*(u+v)) H :=
  ⟨(h.runs g).1.triple g hc hl,(h.runs g).2.triple g hc hl⟩

/-- Only differences, not a contiguous collection of all offsets, are
needed. The parent of a residue two is the next higher quotient. -/
theorem pairs (g : Game u v) (hc : PaperBound u v c)
    (hl : c+2 ≤ H) (base : ∃ x, Full u v x H) (n : Nat) :
    ∃ x, Full u v x H ∧ Full u v (x+n*(3*(v-u))) H := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · obtain ⟨x,b⟩ := base
      exact ⟨x,b,by simpa [z] using b⟩
    let j := (n+1)/3
    obtain ⟨x,l,r⟩ := ih j (by unfold j;omega)
    obtain ⟨lu,lv⟩ := advance l g hc hl
    obtain ⟨ru,rv⟩ := advance r g hc hl
    have lt := g.lt
    have a : 3*j = n ∨ 3*j+1 = n ∨ 3*j = n+1 := by unfold j;omega
    let d := 3*(v-u)
    rcases a with e|e|e
    · have f := congrArg (· * d) e
      rw [Nat.mul_assoc] at f
      refine ⟨_,lu,?_⟩
      rw [show 3*(x+u)+(c+1)*(u+v)+n*d = 3*(x+j*d+u)+(c+1)*(u+v) by omega]
      exact ru
    · have f := congrArg (· * d) e
      rw [Nat.succ_mul (3*j),Nat.mul_assoc] at f
      refine ⟨_,lu,?_⟩
      rw [show 3*(x+u)+(c+1)*(u+v)+n*d = 3*(x+j*d+v)+(c+1)*(u+v) by unfold d at *;omega]
      exact rv
    have f := congrArg (· * d) e
    rw [Nat.succ_mul n,Nat.mul_assoc] at f
    refine ⟨_,lv,?_⟩
    rw [show 3*(x+v)+(c+1)*(u+v)+n*d = 3*(x+j*d+u)+(c+1)*(u+v) by unfold d at *;omega]
    exact ru

private theorem clash (g : Game u v)
    (start : Full u v x H) (finish : Full u v (x+t*(3*(v-u))) H)
    (room : a+b < H) (align : (a+b)*u = a*(u+v))
    (choice : 6*t+1 = a+b ∨ 6*t = a+b+1) : False := by
  have distance : t*(3*(v-u)) + (6*t)*u = (3*t)*(u+v) := by
    rw [show 6*t*u = t*(6*u) by ac_rfl,← Nat.mul_add,
      show 3*(v-u)+6*u = 3*(u+v) by have := g.lt;omega]
    ac_rfl
  have l := finish.lose a (by omega)
  have r := start.lose (3*t) (by omega)
  rcases choice with p|p
  · have eq := congrArg (· * u) p
    rw [Nat.succ_mul (6*t),align] at eq
    apply Tracks.add_u_ne g.pos r
    rwa [show x+3*t*(u+v)+u = x+t*(3*(v-u))+a*(u+v) by omega]
  have eq := congrArg (· * u) p
  rw [Nat.succ_mul (a+b),align] at eq
  apply Tracks.add_u_ne g.pos l
  rwa [show x+t*(3*(v-u))+a*(u+v)+u = x+3*t*(u+v) by omega]

/-- Factoring out the same even number leaves an odd sum exactly
when the original two steps have distinct positive 2-adic orders
and the full common power of two has been removed. -/
theorem mixed (ha : 0 < a) (hb : a < b) (hk : 0 < k) (even : 2 ∣ k)
    (odd : (a+b)%2 = 1) (c : Nat) : ¬ PaperBound (k*a) (k*b) c := by
  have hu := Nat.mul_pos hk ha
  have hv := Nat.mul_lt_mul_of_pos_left hb hk
  have eu := Nat.dvd_mul_right_of_dvd even a
  have ev := Nat.dvd_mul_right_of_dvd even b
  by_cases three : 3 ∣ k*a+k*b
  · exact SumSix.even_steps hu hv (by omega) eu c
  have g : Game (k*a) (k*b) := ⟨hu,hv,eu,ev,three⟩
  have unit : ¬3 ∣ a+b := fun d => three (by
    rw [← Nat.mul_add]; exact Nat.dvd_mul_left_of_dvd d k)
  intro hc
  let H := a+b+c+2
  obtain ⟨x,hx⟩ := many g (a+b+c+1)
  have base : ∃ x, Full (k*a) (k*b) x H :=
    ⟨_,hx.triple g hc (by omega)⟩
  let t := (a+b+1)/6
  obtain ⟨y,l,r⟩ := pairs g hc (by unfold H;omega) base t
  apply clash g l r (a := a) (b := b) (by unfold H;omega)
  · rw [← Nat.mul_add]; ac_rfl
  unfold t
  omega

theorem scaled_two (ha : 0 < a) (hb : a < b) (odd : (a+b)%2 = 1) (c : Nat) :
    ¬ PaperBound (2*a) (2*b) c :=
  mixed ha hb (by decide) (by decide) odd c

end IMark.Long.EvenOrbit
