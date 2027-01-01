import IMark.Research.PulseThick
import IMark.Research.ScaleChange

/-!
# Periodic samples give a full line of seeds or a line of misses

The sample numbers start at one. A period on a tail is enough to
synchronize all three local tests on suitable multiples of that period.
Only one sample then decides which conclusion is valid at every
positive multiple. The line is explicit.
-/

namespace IMark.Long.Pulse

open GrowthSquare Rank
open SmoothDrop (coeff)
open ScaleChange (offset Rare)

variable {u p N x y m n j : Nat}

structure Tail (u p N : Nat) : Prop where
  pos : 0 < p
  period : ∀ n, N ≤ n → (Rare u n ↔ Rare u (n+p))

def Pure (u p : Nat) := ∀ n, 1 ≤ n → (Rare u n ↔ Rare u (n+p))

def SeedLine (u d : Nat) := ∀ x, 0 < x → Seed u (30*(d*x))
def DryLine (u d : Nat) := ∀ x, 0 < x → ¬ Z u (30*(d*x))

theorem Tail.repeat (h : Tail u p N) (hn : N ≤ n) (hd : p ∣ m) :
    Rare u n ↔ Rare u (n+m) := by
  obtain ⟨a,rfl⟩ := hd
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (h.period _ (by omega))

theorem Tail.at_multiples (h : Tail u p N) (hx : N ≤ x) (hy : N ≤ y)
    (dx : p ∣ x) (dy : p ∣ y) (j : Nat) :
    Rare u (x+j) ↔ Rare u (y+j) := by
  apply (h.repeat (by omega : N ≤ x+j) dy).trans
  rw [show x+j+y = y+j+x by omega]
  exact (h.repeat (by omega) dx).symm

theorem raw (u n j : Nat) :
    Raw u (30*n) j ↔ ScaleChange.Bit u (n+j) := by
  unfold Raw ScaleChange.Bit
  rw [Nat.mul_add]

theorem marked (u n : Nat) : Mark u (30*n) ↔ Rare u (n+(2-u)) := by
  unfold Mark Rare
  rw [raw]

private theorem Tail.compare (h : Tail u p N) (hx : N ≤ x) (hy : N ≤ y)
    (dx : p ∣ x) (dy : p ∣ y) : Compare u (30*x) (30*y) := by
  constructor
  · rw [marked,marked]
    exact (h.at_multiples hx hy dx dy _).mp
  intro _ j _
  rw [raw,raw]
  have eq := h.at_multiples hx hy dx dy j
  unfold Rare at eq
  split at eq
  · exact eq
  exact Classical.byContradiction fun bad => bad (by grind)

def stride (p N : Nat) := 216*(p*(N+100))

theorem stride_pos (hp : 0 < p) (N : Nat) : 0 < stride p N :=
  Nat.mul_pos (by decide) (Nat.mul_pos hp (by omega))

theorem stride_dvd (p N : Nat) : p ∣ stride p N :=
  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right p _) _

private theorem Tail.test (h : Tail u p N) (hx : N+100 ≤ x) (dx : p ∣ x) :
    Test u (5*x) := by
  intro r hr
  have pos : 0 < coeff r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨a,ha⟩ := hr.2.2
  have large := Nat.le_mul_of_pos_left x (show 0 < a by omega)
  rw [ha,show 6*a*(5*x) = 30*(a*x) by rw [Nat.mul_assoc,Nat.mul_left_comm a 5]; omega,
    show coeff 36*(5*x) = 30*(216*x) by rw [show coeff 36 = 1296 by decide]; omega]
  exact h.compare (by omega) (by omega) (Nat.dvd_mul_left_of_dvd dx _)
    (Nat.dvd_mul_left_of_dvd dx _)

theorem Tail.line (h : Tail u p N) (g : u = 1 ∨ u = 2) (hx : 0 < x) :
    let b := Rare u (p*(N+100)+(2-u))
    (b → Seed u (30*(stride p N*x))) ∧ (¬ b → ¬ Z u (30*(stride p N*x))) := by
  let z := p*(N+100)
  have big : N+100 ≤ z := Nat.le_mul_of_pos_left (N+100) h.pos
  have size : z ≤ z*x := Nat.le_mul_of_pos_right z hx
  have div : p ∣ z := Nat.dvd_mul_right _ _
  have result := local_test g (n := 5*(z*x)) (by omega)
    (h.test (by omega) (Nat.dvd_mul_right_of_dvd div x))
  have eq : coeff 36*(5*(z*x)) = 30*(stride p N*x) := by
    rw [show coeff 36 = 1296 by decide]
    change 1296*(5*(z*x)) = 30*(216*z*x)
    rw [Nat.mul_assoc 216]
    omega
  rw [eq] at result
  have next := h.at_multiples (by omega : N ≤ z) (y := stride p N*x)
    (by change N ≤ 216*z*x; rw [Nat.mul_assoc]; omega) div
    (Nat.dvd_mul_right_of_dvd (stride_dvd p N) x) (2-u)
  rw [← marked u (stride p N*x)] at next
  exact ⟨fun b => result.1 (next.mp b),fun b => result.2 (fun yes => b (next.mpr yes))⟩

theorem Tail.alternative (h : Tail u p N) (g : u = 1 ∨ u = 2) :
    SeedLine u (stride p N) ∨ DryLine u (stride p N) := by
  by_cases b : Rare u (p*(N+100)+(2-u))
  · exact Or.inl fun _ hx => (h.line g hx).1 b
  exact Or.inr fun _ hx => (h.line g hx).2 b

end IMark.Long.Pulse
