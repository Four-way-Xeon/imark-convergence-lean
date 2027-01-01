import IMark.Research.InverseLimit

/-!
# When an abstract inverse grid can test the true opening

At an internal anchor x count forward, so the bit at the positive
offset t is read at x-t in the inverse grid. Testing the single
offset 3-u recursively at the half and third anchors reproduces
the true positive opening. If such cones exist at every depth,
uniform resetting on this one grid implies a bound for the game.
No assumption of actual realizability of the grid is used here.
-/

namespace IMark.Long.Inverse

open Rank

variable {u v x t L k c : Nat} {i j : Int} {X : Plane}

def Mark (u : Nat) (X : Plane) (i j : Int) (x : Nat) :=
  X i j (x-(3-u)) = true

structure Seed (u v : Nat) (X : Plane) (i j : Int) (x : Nat) : Prop where
  large : v ≤ x
  even : 6 ∣ x
  here : Mark u X i j x
  half : Mark u X (i-1) j (x/2)

def Cone (u v : Nat) (X : Plane) : Nat → Int → Int → Nat → Prop
  | 0, i, j, x => Seed u v X i j x
  | k+1, i, j, x => Seed u v X i j x ∧
      Cone u v X k (i-1) j (x/2) ∧ Cone u v X k i (j-1) (x/3)

def Deep (u v : Nat) (X : Plane) := ∀ k, ∃ i j x, Cone u v X k i j x

def Copy (u v : Nat) (X : Plane) (i j : Int) (x L : Nat) :=
  L ≤ x ∧ ∀ t, 0 < t → t ≤ L → X i j (x-t) = bit 0 (value u v) t

theorem Law.excludes (a : Law u v X) (hit : X i j t = true) :
    X i j (t+u) = false ∧ X i j (t+v) = false ∧
    (2 ∣ t → X (i-1) j (t/2) = false) := by
  have e := a i j t
  unfold Rule gate at e
  rw [hit] at e
  simp at e
  grind

private theorem Seed.initial (seed : Seed u v X i j x) (g : Star u v) (a : Law u v X) :
    Copy u v X i j x v := by
  obtain ⟨large,dv,here,half⟩ := seed
  unfold Mark at here half
  have off : X i j (x-2*(3-u)) = false := by
    by_cases h : X i j (x-2*(3-u)) = true
    · have e := (a.excludes h).2.2 (by unfold Star at g;omega)
      rw [show (x-2*(3-u))/2 = x/2-(3-u) by unfold Star at g;omega,half] at e
      contradiction
    exact Bool.eq_false_iff.mpr h
  refine ⟨large,?_⟩
  intro t ht top
  have after : X i j (x-3) = false := by
    by_cases z : X i j (x-3) = true
    · have e := (a.excludes z).1
      rw [show x-3+u=x-(3-u) by unfold Star at g;omega,here] at e
      contradiction
    exact Bool.eq_false_iff.mpr z
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have first := (a.excludes here).1
    rw [show x-(3-1)+1 = x-1 by omega] at first
    rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl
    · exact first.trans (by decide +kernel)
    · exact here.trans (by decide +kernel)
    · exact after.trans (by decide +kernel)
    exact off.trans (by decide +kernel)
  rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl
  · exact here.trans (by decide +kernel)
  · exact off.trans (by decide +kernel)
  exact after.trans (by decide +kernel)

private theorem copy_input (dv : 6 ∣ x)
    (two : Copy u v X (i-1) j (x/2) L) (three : Copy u v X i (j-1) (x/3) L)
    (pos : 0 < t) (small : t ≤ 2*L) : gate X i j (x-t) = block u v 0 t := by
  have := two.1
  have e2 : 2 ∣ x-t ↔ 2 ∣ t := by omega
  have e3 : 3 ∣ x-t ↔ 3 ∣ t := by omega
  rw [gate,blocked pos]
  simp only [e2,e3]
  congr 1
  · by_cases d : 2 ∣ t
    · rw [show (x-t)/2=x/2-t/2 by omega,two.2 _ (by omega) (by omega)]
    simp [d]
  by_cases d : 3 ∣ t
  · rw [show (x-t)/3=x/3-t/3 by omega,three.2 _ (by omega) (by omega)]
  simp [d]

theorem Cone.copy (patch : Cone u v X k i j x) (g : Star u v) (a : Law u v X) :
    Copy u v X i j x (2^k*v) := by
  induction k generalizing i j x with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact Seed.initial patch g a
  | succ k ih =>
    obtain ⟨seed,h,t₃⟩ := patch
    have two := ih h
    have three := ih t₃
    have := two.1
    rw [Nat.pow_succ',Nat.mul_assoc]
    refine ⟨by omega,?_⟩
    intro t pos small
    induction t using Nat.strongRecOn with
    | ind t prev =>
      by_cases early : t ≤ v
      · exact (seed.initial g a).2 _ pos early
      have := g.pos
      have step := a i j (x-t)
      unfold Rule at step
      rw [copy_input seed.even two three pos small,
        show x-t+u=x-(t-u) by omega,show x-t+v=x-(t-v) by omega,
        prev (t-u) (by omega) (by omega) (by omega),
        prev (t-v) (by omega) (by omega) (by omega)] at step
      rw [zero_tracks (real_follows g.pos.1 g.pos.2 0) t (by omega)]
      exact step

/-- A cone recovers the actual division letters as well as outcomes. -/
theorem Deep.inputs (deep : Deep u v X) (g : Star u v) (a : Law u v X) (N : Nat) :
    ∃ i j x, N ≤ x ∧ ∀ t, 0 < t → t ≤ N → gate X i j (x-t) = block u v 0 t := by
  obtain ⟨i,j,x,seed,h,t₃⟩ := deep (N+1)
  have two := h.copy g a
  have three := t₃.copy g a
  have := g.pos
  have := Nat.le_mul_of_pos_right (2^N) (show 0 < v by omega)
  have := Nat.lt_two_pow_self (n := N)
  have := two.1
  exact ⟨i,j,x,by omega,fun t pos ht => copy_input seed.even two three pos (by omega)⟩

/-- The transfer to the true binary game loses no time. -/
theorem Deep.sync (deep : Deep u v X) (g : Star u v) (a : Law u v X)
    (reset : Resolves u v c X) : Sync u v c (block u v 0) := by
  intro b p q l r m late
  obtain ⟨i,j,x,space,inputs⟩ := deep.inputs g a (m+v)
  let s := x+1-(m+v)
  have := g.pos
  have run {f : Nat → Bool} (track : Rank.Tracks u v b (block u v 0) f) :
      On u v (gate X i j) (fun t => f (x-t)) s c := by
    intro t lo hi
    unfold s at lo hi
    have eq := inputs (x-t) (by omega) (by omega)
    rw [show x-(x-t) = t by omega] at eq
    dsimp only [Rule]
    rw [eq,track (x-t) (by omega),Nat.sub_sub,Nat.sub_sub]
  have eq := reset i j s _ _ (run l) (run r) (v-1) (by omega)
  rwa [show x-(s+(v-1)) = m by unfold s;omega] at eq

theorem Deep.uniform (deep : Deep u v X) (g : Star u v) (a : Law u v X)
    (reset : Resolves u v c X) : ∃ b, PaperBound u v b := by
  have sync := deep.sync g a reset
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,bound_of_zero14 sync⟩
  exact ⟨_,bound_of_zero23 sync⟩

end IMark.Long.Inverse
