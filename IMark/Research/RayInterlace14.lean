import IMark.Research.RayMark14Check
import IMark.Research.RayDrift14
import IMark.Research.FiveTest

/-!
# When two odd marks in the first game force a losing centre

A mark at x has residue 3 modulo 10. Its partner is at 2*x-3,
whose centre is five places to the left of twice the first centre.
A simultaneous pair forces a losing centre in a fixed list of four.
In the other direction, a first losing centre with a regular half
window forces this pair. Both implications use just the game rules.
-/

namespace IMark.Long.FirstEvent14.Interlace

open Tracks
open Drift (Z)

variable {x k L : Nat}

private theorem lift (p : Mark.Hit x) (u : ¬ Z (3*x+1))
    (v : ¬ Z ((3*x+1)/2)) : Z (3*x-3) ∧ Z (3*x+2) ∧ Z (3*x+4) := by
  obtain ⟨d,z⟩ := p
  have tr : value 1 4 (3*x) ≠ 0 := fun e => quotient_ne (.inr rfl) (by omega) e z
  have left : value 1 4 (3*x-3) = 0 := by
    apply Classical.byContradiction
    intro no
    have q := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ 3*x+1) u
      (by rwa [show 3*x+1-4=3*x-3 by omega]) (by rwa [Nat.add_sub_cancel])
    rcases gate_cases q with ⟨a,e⟩ | ⟨a,_⟩
    · exact v e
    · omega
  have middle : value 1 4 (3*x+2) = 0 := by
    apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨?_,u,?_⟩
    · rw [show 3*x+2-4=3*x-3+1 by omega]
      exact add_u_ne (by decide) left
    · intro g
      have := gate_dvd g
      omega
  refine ⟨left,middle,?_⟩
  refine (real_zero_iff (by decide) (by decide) (by omega)).mpr ⟨?_,?_,?_⟩
  · rwa [Nat.add_sub_cancel]
  · rw [show 3*x+4-1=3*x+2+1 by omega]
    exact add_u_ne (by decide) middle
  · intro g
    have := gate_dvd g
    omega

private theorem triple_right (hx : 3 ≤ x) (z : Z x)
    (b : Z (2*x-3)) (l : Z (3*x-3)) : Z (6*x+5) := by
  have a' : Z (6*x-5) := by
    apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨?_,?_,?_⟩
    · intro t
      apply quotient_ne (d := 3) (.inr rfl) (by omega) _ b
      rwa [show 3*(2*x-3)=6*x-5-4 by omega]
    · intro t
      apply quotient_ne (d := 2) (.inl rfl) (by omega) _ l
      rwa [show 2*(3*x-3)=6*x-5-1 by omega]
    · intro g
      have := gate_dvd g
      omega
  have a : Z (6*x) := by
    have f := (real_step (by decide) (by decide) a').2.2
    rw [show 6*x-5+(1+4)=6*x by omega] at f
    apply f.mpr
    intro g
    rcases gate_cases g with ⟨_,t⟩ | ⟨_,t⟩
    · apply quotient_ne (d := 3) (.inr rfl) (by omega) _ z
      rwa [show 3*x=6*x/2 by omega]
    · apply quotient_ne (d := 2) (.inl rfl) (by omega) _ z
      rwa [show 2*x=6*x/3 by omega]
  have c : Z (6*x+5) := by
    apply (real_step (by decide) (by decide) a).2.2.mpr
    intro g
    have := gate_dvd g
    omega
  exact c

private theorem bridge (w : Z (3*x+4))
    (c : Z (6*x+5)) (u : ¬ Z (2*x+4)) (v : ¬ Z (3*x+6)) :
    Z (6*x+12) := by
  have d : Z (6*x+10) := by
    apply (real_step (by decide) (by decide) c).2.2.mpr
    intro g
    rcases gate_cases g with ⟨_,t⟩ | ⟨e,_⟩
    · apply add_u_ne (by decide) w
      rwa [show 3*x+4+1=(6*x+5+(1+4))/2 by omega]
    · omega
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · intro t
    apply quotient_ne (d := 2) (.inl rfl) (by omega) _ w
    rwa [show 2*(3*x+4)=6*x+12-4 by omega]
  · rw [show 6*x+12-1=6*x+10+1 by omega]
    exact add_u_ne (by decide) d
  · intro g
    rcases gate_cases g with ⟨_,t⟩ | ⟨_,t⟩
    · apply v
      rwa [show 3*x+6=(6*x+12)/2 by omega]
    · apply u
      rwa [show 2*x+4=(6*x+12)/3 by omega]

/-- Two odd left marks whose centres are n and 2*n-5. -/
def Pair (x : Nat) := Mark.Hit x ∧ Z (2*x-3)

def clear (x : Nat) := ¬ Z ((3*x+1)/2) ∧ ¬ Z (3*x+1)

/-- When both first candidates win, the pair moves up by one
ternary level and exactly one of the other two candidates loses. -/
theorem advance (p : Pair x) (h : clear x) :
    Pair (3*x+4) ∧ (Z (6*x+12) ↔ ¬ Z (2*x+4)) := by
  obtain ⟨a,m,b⟩ := lift p.1 h.2 h.1
  have r := p.1.1
  have t := triple_right (by omega) p.1.2 p.2 a
  refine ⟨⟨⟨by omega,b⟩,?_⟩,?_,?_⟩
  · rw [show 2*(3*x+4)-3=6*x+5 by omega]
    exact t
  · intro u
    apply quotient_ne (d := 3) (.inr rfl) (by omega)
    rwa [show 3*(2*x+4)=6*x+12 by omega]
  · intro u
    apply bridge b t u
    rw [show 3*x+6=3*x+2+4 by omega]
    exact add_v_ne (by decide) m

/-- One of four explicitly listed multiples of five must lose.
The companion module shows that none can be deleted from this list. -/
theorem collision (p : Pair x) :
    Z ((3*x+1)/2) ∨ Z (3*x+1) ∨ Z (2*x+4) ∨ Z (6*x+12) := by
  by_cases u : Z ((3*x+1)/2)
  · exact .inl u
  right
  by_cases v : Z (3*x+1)
  · exact .inl v
  right
  by_cases e : Z (2*x+4)
  · exact .inl e
  exact .inr ((advance p ⟨u,v⟩).2.mpr e)

theorem centre (p : Pair x) :
    ∃ c, 3*x+1 ≤ 2*c ∧ c ≤ 6*x+12 ∧ 5 ∣ c ∧ Z c := by
  have d := p.1.1
  rcases collision p with h|h|h|h <;> exact ⟨_,by omega,by omega,by omega,h⟩

theorem forbidden (h : Sparse.LastFive 1 4 L) (q : Mark.Hit x)
    (t : 2*L < 3*x+1) : ¬ Z (2*x-3) := by
  intro b
  obtain ⟨c,a,_,d,z⟩ := centre ⟨q,b⟩
  exact h.2.2 c (by omega) d z

theorem pointwise (h : ∀ N, ∃ x, N ≤ x ∧ Pair x) : Rank.Pointwise 1 4 := by
  apply (Stars.pointwise_iff_five (Or.inl ⟨rfl,rfl⟩)).mpr
  intro N
  obtain ⟨x,hx,p⟩ := h N
  obtain ⟨c,a,_,d,z⟩ := centre p
  exact ⟨c,by omega,d,z⟩

open Waves14 OffsetGrid

private theorem support (hk : 40 ≤ k) (h : Window k)
    (hp : ∀ j, 1 ≤ j → j ≤ 5 → ¬ Z (5*(k-j))) (z : Z (5*k)) :
    6 ∣ k ∧ Z (5*(k/2)-2) ∧ Z (5*k/3-7) := by
  obtain ⟨ev,d,a,b⟩ := Drift.pair hk h (fun j l r => hp j l (by omega)) z
  have left : Z (5*(k/2-2)-1) := by
    apply h.left _ (by omega) (by omega)
    · intro t
      have := h.triple _ (by omega) (by omega) t
      omega
    · intro t
      have := h.triple _ (by omega) (by omega) t
      omega
  have u : ¬ Z (5*k-21) := by
    rw [show 5*k-21=5*(k-3)-2-4 by omega]
    exact sub_v_ne (by decide) (by omega) b
  have v : ¬ Z (5*k-21-1) := by
    intro t
    apply quotient_ne (d := 2) (.inl rfl) (by omega) _ left
    rwa [show 2*(5*(k/2-2)-1)=5*k-21-1 by omega]
  have w : ¬ Z (5*k-21-4) := by
    rw [show 5*k-21-4=5*(k-5) by omega]
    exact hp 5 (by decide) (by decide)
  refine ⟨by omega,a,?_⟩
  rcases gate_cases (gate_of_ne (by decide) (by decide) (by omega) u w v)
    with ⟨e,_⟩ | ⟨_,q⟩
  · omega
  · rwa [show 5*k/3-7=(5*k-21)/3 by omega]

/-- Under a regular half window, the first losing centre after a gap
of five is characterized by this pair and a winning third. -/
theorem first_iff (hk : 40 ≤ k) (h : Zone (5*(k/2)) 36003)
    (hp : ∀ j, 1 ≤ j → j ≤ 5 → ¬ Z (5*(k-j))) :
    Z (5*k) ↔ 6 ∣ k ∧ Pair (5*(k/6)-2) ∧ ¬ Z (5*k/3) := by
  constructor
  · intro z
    obtain ⟨d,a,b⟩ := support hk (of_zone h) hp z
    have odd := event_odd (h.trim (by decide)) a
    have pre := (from_event (h.trim (by decide)) a).2
    refine ⟨d,⟨⟨by omega,?_⟩,?_⟩,?_⟩
    · rwa [show k/6=k/2/3 by omega]
    · rwa [show 2*(5*(k/6)-2)-3=5*k/3-7 by omega]
    · apply quotient_ne (d := 3) (.inr rfl) (by omega)
      rwa [show 3*(5*k/3)=5*k by omega]
  · rintro ⟨d,p,q⟩
    let x := 5*(k/6)-2
    have res : x%10=3 := p.1.1
    have eq : 6*x+12=5*k := by unfold x; omega
    have near : ¬ Z (3*x+1) := weight_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 36003)
      (h.high _ (by omega) (by omega) (by omega)))
    have small : Zone ((3*x+1)/2) 1 :=
      (h.sub (y := 3*x+1) (s := 2) (by omega) (by omega) (by omega)).half
        (by omega) (by decide)
    have u : ¬ Z ((3*x+1)/2) := weight_pos.mp (small.high _ (by omega) (by omega) rfl)
    have v : ¬ Z (2*x+4) := by rwa [show 2*x+4=5*k/3 by omega]
    rw [← eq]
    have h' := (collision (x := x) p).resolve_left u
    exact (h'.resolve_left near).resolve_left v

end IMark.Long.FirstEvent14.Interlace
