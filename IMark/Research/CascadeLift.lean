import IMark.Research.CascadeSeparate
import IMark.Research.CascadeColour
import IMark.Research.OutcomeTransport

/-!
# From a single centre to separated extra losses on every late scale

The forward transport error is measured at the old position.
Select one of nine colours after incorporating the initial
multiplier into the dyadic exponent of the forward transport.
-/

namespace IMark.Long.Cascade

open Mantissa OutcomeLoss

variable {u v k n N D H : Nat} {P : Nat → Prop}

def source (D : Nat) := 1000000000000000000*(2*D*(2*D))

theorem source_big (hd : 1 ≤ D) : 1000000000000000000*D ≤ source D := by
  unfold source
  have : 2*D ≤ 2*D*(2*D) := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem Seed.range {s : Seed} (hs : s.Good (center u v) n D)
    (large : source D ≤ n) :
    OutcomeLoss.start ≤ 5*s.x ∧ 5*s.x+OutcomeLoss.error ≤ 16*n := by
  obtain ⟨ha,hd,_,h⟩ := hs
  have pos := s.pos
  have dpos := Nat.le_trans pos hd
  have size := Nat.le_trans (source_big dpos) large
  have one : n ≤ s.a*n := Nat.le_mul_of_pos_left _ (by omega)
  have two := Nat.mul_le_mul_right n (show s.a ≤ 2 by omega)
  have small : s.x ≤ s.d*s.x := Nat.le_mul_of_pos_left _ pos
  unfold Near at h
  unfold OutcomeLoss.start OutcomeLoss.error
  constructor
  · apply Nat.le_of_not_gt
    intro short
    have t := Nat.mul_le_mul hd (show s.x ≤ 10000000000000000 by omega)
    rw [Nat.mul_comm D] at t
    omega
  omega

structure Flight where
  z : Nat
  w : Nat
  j : Nat

structure Arrives (u v N H : Nat) (s : Seed) (f : Flight) : Prop where
  lo : N ≤ f.z
  hi : f.z < 3457*N
  extra : OutcomeLoss.extra u v f.z
  colour : f.w ≤ 7
  height : H ≤ 3^f.j
  close : Near (3^f.j*(5*s.x)) (2^f.w*f.z) (3^f.j*(78732*52388480))

private theorem fly (g : Rank.Star u v) (hd : source D ≤ n)
    (hs : 1 ≤ H) (big : H*(16*n) ≤ N) {s : Seed} (h : s.Good (center u v) n D) :
    ∃ f, Arrives u v N H s f := by
  have r := Seed.range h hd
  have size := Nat.le_trans (Nat.le_mul_of_pos_left (16*n) hs) big
  obtain ⟨z,w,j,l,b,e,c,up,dn⟩ :=
    transport g (5*s.x) N r.1 (by omega) (of_center g _ h.2.2.1)
  refine ⟨⟨z,w,j⟩,l,b,e,c,?_,?_⟩
  · change H ≤ 3^j
    have pos : 0 < 16*n := by
      have := r.2
      unfold OutcomeLoss.error at this
      omega
    apply Nat.le_of_mul_le_mul_right _ pos
    have pre : z ≤ 2^w*z := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    exact Nat.le_trans big (Nat.le_trans l (Nat.le_trans pre
      (Nat.le_trans up (Nat.mul_le_mul_left _ r.2))))
  change Near (3^j*(5*s.x)) (2^w*z) (3^j*OutcomeLoss.error)
  rw [Nat.mul_add] at up
  exact ⟨dn,up⟩

def Seed.bit (s : Seed) := if s.a = 1 then 1 else 0

def Seed.normal (s : Seed) : Seed := ⟨2,s.i,s.j,2^s.bit*s.x⟩

private theorem normal_good {s : Seed} (hs : s.Good P n D) :
    s.normal.Good (fun _ => True) n (2*D) := by
  obtain ⟨ha,sd,_,e⟩ := hs
  refine ⟨.inr rfl,by change s.d ≤ 2*D;omega,trivial,?_⟩
  change Near (s.d*(2^s.bit*s.x)) (2*n) (2*D)
  rcases ha with h|h
  · rw [Seed.bit,ite_eq_left h, Nat.pow_one,Nat.mul_left_comm s.d 2]
    rw [h,Nat.one_mul] at e
    exact e.mul 2
  rw [Seed.bit,ite_eq_right (by omega),Nat.pow_zero,Nat.one_mul]
  rw [h] at e
  exact e.widen (by omega)

private theorem normal_apart {s t : Seed} (h : s.Apart t) : s.normal.Apart t.normal := by
  rcases h with a|⟨e,f,g⟩
  · exact .inl a
  refine .inr ⟨e,rfl,?_⟩
  change 2^s.bit*s.x+100000000000000 ≤ 2^t.bit*t.x
  have eq : s.bit = t.bit := by simp only [Seed.bit,f]
  rw [eq]
  have m := Nat.mul_le_mul_left (2^t.bit) g
  rw [Nat.mul_add] at m
  have := Nat.le_mul_of_pos_left 100000000000000
    (Nat.pow_pos (n := t.bit) (by decide : 0 < 2))
  omega

def colour (s : Seed) (f : Flight) := f.w+s.bit

private theorem normal_near {s : Seed} {f : Flight} (h : Arrives u v N H s f) :
    Near (3^f.j*(5*s.normal.x)) (2^(colour s f)*f.z) (3^f.j*(2*(78732*52388480))) := by
  have e := h.close.mul (2^s.bit)
  change Near (3^f.j*(5*(2^s.bit*s.x))) (2^(f.w+s.bit)*f.z) _
  rw [Nat.pow_add,show 3^f.j*(5*(2^s.bit*s.x)) = 2^s.bit*(3^f.j*(5*s.x)) by ac_rfl,
    show 2^f.w*2^s.bit*f.z = 2^s.bit*(2^f.w*f.z) by ac_rfl]
  apply e.widen
  rw [Nat.mul_left_comm]
  have le : 2^s.bit ≤ 2 := by unfold Seed.bit;split <;> decide
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)

private theorem small_colour {s : Seed} {f : Flight} (h : Arrives u v N H s f) :
    colour s f < 9 := by
  have := h.colour
  unfold colour Seed.bit
  split <;> omega

private theorem far {s t : Seed} (hs : s.Good (center u v) n D)
    (ht : t.Good (center u v) n D)
    (different : s.Apart t ∨ t.Apart s) (large : source D ≤ n) {f g : Flight}
    (a : Arrives u v N H s f) (b : Arrives u v N H t g)
    (same : colour s f = colour t g) (order : g.j ≤ f.j)
    (close : Near f.z g.z H) : False := by
  have h := normal_near b
  rw [← same] at h
  have cap : 2^(colour s f) ≤ 256 :=
    Nat.pow_le_pow_right (by decide) (show colour s f ≤ 8 by have := small_colour a;omega)
  have apart := different.imp normal_apart normal_apart
  exact Seed.no_ratio (normal_good hs) (normal_good ht) rfl apart large (f.j-g.j)
    (undo order cap b.height (normal_near a) h close)

theorem Collected.pack (h : Collected (center u v) n D (9*k)) (g : Rank.Star u v)
    (large : source D ≤ n) (hs : 1 ≤ H) (big : H*(16*n) ≤ N) :
    Packed (OutcomeLoss.extra u v) N k H := by
  obtain ⟨s,good,distinct⟩ := h
  have choose (i : Nat) : ∃ f, i < 9*k → Arrives u v N H (s i) f := by
    by_cases p : i < 9*k
    · obtain ⟨f,hf⟩ := fly g large hs big (good i p)
      exact ⟨f,fun _ => hf⟩
    exact ⟨⟨0,0,0⟩,fun bad => (p bad).elim⟩
  obtain ⟨f,pass⟩ := Classical.skolem.mp choose
  apply packed_of_colours (fun i => (f i).z) (fun i => colour (s i) (f i))
  · intro i hi
    have a := pass i hi
    exact ⟨a.lo,a.hi,a.extra⟩
  · exact fun i hi => small_colour (pass i hi)
  intro i j ij hj eq
  have hi : i < 9*k := by omega
  have a := pass i hi
  have b := pass j hj
  apply Classical.byContradiction
  intro no
  have close : Near (f i).z (f j).z H := by unfold Near;omega
  rcases Nat.le_total (f j).j (f i).j with l|l
  · exact far (good i hi) (good j hj) (.inl (distinct i j ij hj)) large a b
      eq l close
  exact far (good j hj) (good i hi) (.inr (distinct i j ij hj)) large b a
    eq.symm l close.symm

end IMark.Long.Cascade
