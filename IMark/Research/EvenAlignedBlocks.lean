import IMark.Research.EvenAlignedPaths
import IMark.Research.EvenGrowth

/-!
# Long losing blocks in prescribed odd classes

Write the common factor as A, the sum of the steps as 2Ah and
their difference as 2Ad. The two choices of subtraction, followed
by tripling, realize the paths from `EvenAlignedPaths` in parallel.
We keep a bound on the distance to the next block of any fixed size,
so that blocks in different classes can later be placed together.
-/

namespace IMark.Long.EvenAligned

open Tracks EvenOrbit

variable {u v A h d c i j b H r : Nat}

/-- Every interval of some fixed width contains a suitable origin. -/
def Near (P : Nat → Prop) := ∃ B, ∀ a, ∃ b, a ≤ b ∧ b ≤ a+B ∧ P b

theorem Near.scale {P Q : Nat → Prop} {k D : Nat} (many : Near P) (pos : 0 < k)
    (step : ∀ b, P b → ∃ t, k*b ≤ t ∧ t ≤ k*b+D ∧ Q t) : Near Q := by
  obtain ⟨B,hit⟩ := many
  refine ⟨k+k*B+D,fun a => ?_⟩
  obtain ⟨b,lo,hi,p⟩ := hit (a/k+1)
  obtain ⟨t,left,right,q⟩ := step b p
  have lower := Nat.mul_le_mul_left k lo
  have upper := Nat.mul_le_mul_left k hi
  have := Nat.lt_mul_div_succ a pos
  have := Nat.mul_div_le a k
  rw [Nat.mul_add, Nat.mul_succ] at upper
  exact ⟨t,by omega,by omega,q⟩

theorem Near.mono {P Q : Nat → Prop} (many : Near P)
    (sub : ∀ b, P b → Q b) : Near Q := by
  obtain ⟨B,hit⟩ := many
  refine ⟨B,fun a => ?_⟩
  obtain ⟨b,lo,hi,p⟩ := hit a
  exact ⟨b,lo,hi,sub b p⟩

theorem mod_small {a b k m : Nat} (dv : k ∣ m) (e : a%m = b%m) : a%k = b%k := by
  rw [← Nat.mod_mod_of_dvd a dv,← Nat.mod_mod_of_dvd b dv,e]

theorem drop_add {a b k : Nat} (dv : k ∣ b) : (a+b)%k = a%k := by
  obtain ⟨j,rfl⟩ := dv
  simp

theorem near_residue (a r : Nat) (pos : 0 < A) :
    ∃ b, a ≤ b ∧ b ≤ a+2*A ∧ b%A = r%A := by
  have := Nat.mod_lt r pos
  have := Nat.mul_div_le a A
  have := Nat.lt_mul_div_succ a pos
  refine ⟨r%A+A*(a/A+1),by omega,?_,by simp⟩
  rw [Nat.mul_succ]
  omega

structure Setup (u v A h d c : Nat) extends Game u v where
  size : 0 < A
  even : 2 ∣ A
  step : u%(2*A) = A
  sum : u+v = 2*A*h
  diff : v-u = 2*A*d
  unit : Nat.Coprime h d
  bound : PaperBound u v c

namespace Setup

variable (s : Setup u v A h d c)
include s

theorem positive : 0 < h := by
  have := s.sum
  have := s.pos
  exact (Nat.pos_of_mul_pos_left (show 0 < 2*A*h by omega))

theorem lt_half : d < h := by
  have := s.sum
  have := s.diff
  have := s.pos
  exact Nat.lt_of_mul_lt_mul_left (show 2*A*d < 2*A*h by omega)

theorem divides : 2*A ∣ u+v := ⟨h,s.sum⟩

theorem au : A ∣ u := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd u (Nat.dvd_mul_left A 2),s.step,Nat.mod_self]

theorem aw : A ∣ u+v := Nat.dvd_trans (Nat.dvd_mul_left A 2) s.divides

theorem three {m : Nat} (dv : m ∣ u+v) : Nat.Coprime m 3 := by
  have nd : ¬3 ∣ m := fun e => s.free (Nat.dvd_trans e dv)
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec]
  rcases (show m%3=1 ∨ m%3=2 by omega) with e | e <;> rw [e] <;> decide

private theorem source (odd : r%2 = 1) :
    ∃ z, z%2 = 1 ∧ ∀ b, b%A = z%A → (3*b)%A = r%A := by
  obtain ⟨z,_,e⟩ := preimage (s.three s.aw) (Nat.mod_lt r s.size)
  have := mod_small s.even e
  refine ⟨z,by omega,fun b hb => ?_⟩
  rw [← Nat.mul_mod_mod, hb, Nat.mul_mod_mod,e]

/- The two possible origins in the growth lemma are retained here. -/
private theorem grow (run : Run u v b H) (pos : 0 < H) :
    ∃ t, 3*b ≤ t ∧ t ≤ 3*b+(H*(u+v)+u) ∧ t%A = (3*b)%A ∧ Run u v t (H+1) := by
  have monotone {i j : Nat} (le : i ≤ j) (hj : j < 3*H)
      (z : value u v (3*b+i*(u+v)) = 0) : value u v (3*b+j*(u+v)) = 0 := by
    induction j with
    | zero => rwa [show i=0 by omega] at z
    | succ j ih =>
      by_cases eq : i = j+1
      · rwa [eq] at z
      have clean := run.free s.toGame hj
      rw [Nat.succ_mul j,← Nat.add_assoc] at clean ⊢
      exact (real_step s.pos s.lt (ih (by omega) (by omega))).2.2.mpr clean
  by_cases mid : value u v (3*b+H*(u+v)) = 0
  · refine ⟨3*b+H*(u+v)+u,by omega,by omega,?_,⟨?_,?_⟩⟩
    · rw [drop_add s.au,drop_add (Nat.dvd_mul_left_of_dvd s.aw H)]
    · have := s.toGame.odd run.odd H
      have := s.eu
      omega
    intro k hk
    rw [Nat.add_right_comm _ u,Nat.add_assoc (3*b),← Nat.add_mul]
    exact add_u_ne s.pos (monotone (by omega) (by omega) mid)
  refine ⟨3*b,by omega,by omega,rfl,⟨by have := run.odd;omega,?_⟩⟩
  intro k hk z
  exact mid (monotone (by omega) (by omega) z)

private theorem runs (H : Nat) (odd : r%2 = 1) :
    Near (fun b => b%A = r%A ∧ Run u v b (H+1)) := by
  induction H generalizing r with
  | zero =>
    refine ⟨2*A+u,fun a => ?_⟩
    obtain ⟨b,lo,hi,e⟩ := near_residue a r s.size
    have one : ∃ t, b ≤ t ∧ t ≤ b+u ∧ t%A = r%A ∧ value u v t ≠ 0 := by
      by_cases z : value u v b = 0
      · exact ⟨b+u,by omega,by omega,(drop_add s.au).trans e,add_u_ne s.pos z⟩
      exact ⟨b,by omega,by omega,e,z⟩
    obtain ⟨t,l,h,et,win⟩ := one
    refine ⟨t,by omega,by omega,et,⟨(mod_small s.even et).trans odd,?_⟩⟩
    intro k hk
    simpa [show k=0 by omega] using win
  | succ H ih =>
    obtain ⟨z,oz,src⟩ := s.source odd
    apply (ih oz).scale (D := (H+1)*(u+v)+u) (by decide : 0 < 3)
    rintro b ⟨e,run⟩
    obtain ⟨t,l,h,et,win⟩ := s.grow run (by omega)
    exact ⟨t,l,h,et.trans (src b e),win⟩

private theorem trim {a k : Nat} (lt : k < 6*h)
    (f : Full u v (a+2*A*k) (H+c+6)) :
    Full u v (a+6*(u+v)+2*A*(k%h)) H := by
  have qr := congrArg (2*A * ·) (Nat.mod_add_div k h)
  rw [Nat.mul_add,← Nat.mul_assoc (2*A) h,← s.sum,Nat.mul_comm (u+v)] at qr
  have small := (Nat.div_lt_iff_lt_mul s.positive).mpr lt
  have extra := congrArg (· * (u+v)) (show 6-k/h+k/h=6 by omega)
  rw [Nat.add_mul] at extra
  rw [show a+6*(u+v)+2*A*(k%h) = a+2*A*k+(6-k/h)*(u+v) by omega]
  refine ⟨?_,?_⟩
  · have := f.odd
    have := Nat.dvd_mul_left_of_dvd (Nat.dvd_add s.eu s.ev) (6-k/h)
    omega
  intro i hi
  rw [Nat.add_assoc,← Nat.add_mul]
  exact f.lose _ (by have := Nat.sub_le 6 (k/h); omega)

private theorem cluster (n H : Nat) (odd : r%2 = 1) :
    Near (fun b => b%A = r%A ∧ ∀ i, i < h → Path h d n i →
      Full u v (b+2*A*i) H) := by
  induction n generalizing r H with
  | zero =>
    obtain ⟨z,oz,src⟩ := s.source odd
    apply (s.runs (H+c+1) oz).scale (D := (c+1)*(u+v)) (by decide : 0 < 3)
    rintro b ⟨e,run⟩
    refine ⟨3*b+(c+1)*(u+v),by omega,by omega,?_,?_⟩
    · rw [drop_add (Nat.dvd_mul_left_of_dvd s.aw (c+1)),src b e]
    intro i _ path
    change i = 0 at path
    rw [path,Nat.mul_zero,Nat.add_zero]
    have full := run.triple s.toGame s.bound (by omega)
    exact ⟨full.odd,fun i hi => full.lose i (by omega)⟩
  | succ n ih =>
    obtain ⟨z,oz,src⟩ := s.source odd
    apply (ih (H+c+6) oz).scale
      (D := 3*u+(c+1)*(u+v)+6*(u+v)) (by decide : 0 < 3)
    rintro b ⟨e,paths⟩
    refine ⟨3*(b+u)+(c+1)*(u+v)+6*(u+v),by omega,by omega,?_,?_⟩
    · rw [drop_add (Nat.dvd_mul_left_of_dvd s.aw 6),
        drop_add (Nat.dvd_mul_left_of_dvd s.aw (c+1)),src _ ((drop_add s.au).trans e)]
    intro i _ path
    obtain ⟨j,hj,prev,choice⟩ := path
    obtain ⟨l,t⟩ := (paths j hj prev).runs s.toGame
    rcases choice with rfl | rfl
    · apply s.trim (by omega)
      rw [show 3*(b+u)+(c+1)*(u+v)+2*A*(3*j) =
          3*(b+2*A*j+u)+(c+1)*(u+v) by rw [Nat.mul_left_comm (2*A) 3];omega]
      exact l.triple s.toGame s.bound (by omega)
    apply s.trim (by have := s.lt_half;omega)
    rw [show 3*(b+u)+(c+1)*(u+v)+2*A*(3*(j+d)) =
        3*(b+2*A*j+v)+(c+1)*(u+v) by
      rw [Nat.mul_left_comm (2*A) 3,Nat.mul_add (2*A) j d,← s.diff]
      have := s.lt
      omega]
    exact t.triple s.toGame s.bound (by omega)

/-- For each requested length L, a whole odd class modulo 2A is
losing on a length L interval within bounded distance of any origin.
Its reduction modulo A can be prescribed in advance. -/
theorem blocks (L : Nat) (odd : r%2 = 1) :
    Near (fun b => b%A = r%A ∧ ∀ m, b ≤ m → m ≤ b+L →
      m%(2*A) = b%(2*A) → value u v m = 0) := by
  apply (s.cluster h (L+1) odd).mono
  rintro b ⟨e,paths⟩
  refine ⟨e,?_⟩
  intro m lo hi eq
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  have qr := congrArg (2*A * ·) (Nat.mod_add_div k h)
  rw [Nat.mul_add,← Nat.mul_assoc (2*A) h,← s.sum,Nat.mul_comm (u+v)] at qr
  have small := Nat.mod_lt k s.positive
  have cop := s.three (show h ∣ u+v by rw [s.sum];exact Nat.dvd_mul_left _ _)
  have f := paths _ small (all_paths s.positive cop s.unit small)
  have le := Nat.le_mul_of_pos_right (k/h) (Nat.add_pos_left s.pos v)
  rw [show m = b+2*A*(k%h)+k/h*(u+v) by omega]
  exact f.lose _ (by omega)

end Setup
end IMark.Long.EvenAligned
