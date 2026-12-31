import IMark.Research.Later
import IMark.Research.RankCuts

/-!
# Local obstructions to two-state behaviour on projected rows

A row tests one residue class modulo five. In a dense interval each pair
of consecutive entries contains a zero. In a dry interval no entry is
a zero. All endpoints in `DenseAt` and `DryAt` are measured at the original
scale, so that a row at divisor d is tested at d times its heap sizes.

The two games will need three separate local implications. We first
define their common interface and the arithmetic for placing the
corresponding finite tests in an arbitrary interval.
-/

namespace IMark.Long.FirstGrid

open Later

abbrev Z (u v n : Nat) := value u v n = 0

variable {u v : Nat}

/-- Modulo five, the cube of each nonzero residue is its inverse. -/
def phase (q d : Nat) := d^3*q

theorem phase_mul (q d i : Nat) (hi : ¬5 ∣ i) :
    (i*phase q (d*i))%5 = phase q d%5 := by
  have e : (i*i^3)%5 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    rcases (by omega : i%5 = 1 ∨ i%5 = 2 ∨ i%5 = 3 ∨ i%5 = 4) with h|h|h|h <;>
      rw [h] <;> decide
  have m : i*phase q (d*i) = (i*i^3)*phase q d := by
    unfold phase
    rw [Nat.mul_pow]
    ac_rfl
  rw [m, Nat.mul_mod, e, Nat.one_mul, Nat.mod_mod]

def DenseAt (u v q A B d : Nat) : Prop :=
  ∀ n, n%5 = phase q d%5 → A ≤ d*n → d*n ≤ B → Z u v n ∨ Z u v (n+5)

def DryAt (u v q A B d : Nat) : Prop :=
  ∀ n, n%5 = phase q d%5 → A ≤ d*n → d*n ≤ B → ¬ Z u v n

def NearDense (u v k r p δ : Nat) : Prop :=
  ∀ b, b%5 = (r*p)%5 ∧ r*p ≤ b+δ ∧ b ≤ r*p+δ → P u v k r b ∨ P u v k r (b+5)

def NearDry (u v k r p δ : Nat) : Prop :=
  ∀ b, b%5 = (r*p)%5 ∧ r*p ≤ b+δ ∧ b ≤ r*p+δ → ¬ P u v k r b

variable {q A B d M R k i r p δ : Nat}

structure Window (q A B d M R k p : Nat) : Prop where
  lo : A+d*R ≤ d*M*(k+p)
  hi : d*M*(k+p)+d*R ≤ B
  aligned : (M*(k+p))%5 = phase q d%5

theorem window (q : Nat) (hd : 0 < d) (hm : 0 < M ∧ ¬5 ∣ M ∧ 0 < p)
    (hw : A+d*(M*(4+p)+2*R) ≤ B) : ∃ k, Window q A B d M R k p := by
  let a := (A+d*R)/(d*M)
  let x := phase q (d*M)
  let k := a+(x%5+5-(a+p)%5)%5
  have low : a+1 ≤ k+p := by unfold k; omega
  have high : k+p ≤ a+(4+p) := by unfold k; omega
  have lo := Nat.lt_mul_div_succ (A+d*R) (Nat.mul_pos hd hm.1)
  have hi := Nat.mul_div_le (A+d*R) (d*M)
  refine ⟨k,Nat.le_trans (Nat.le_of_lt lo) (Nat.mul_le_mul_left _ low),?_,?_⟩
  · have step := Nat.mul_le_mul_left (d*M) high
    rw [Nat.mul_add (d*M) a, Nat.mul_assoc d M (4+p)] at step
    rw [Nat.mul_add d,show d*(2*R) = 2*(d*R) by ac_rfl] at hw
    unfold a at step
    omega
  · have e : (k+p)%5 = x%5 := by unfold k; omega
    rw [← phase_mul q d M hm.2.1,Nat.mul_mod M,Nat.mul_mod M (phase _ _),e]

private theorem Window.inside (w : Window q A B d M R k p) (he : i*r = M)
    (hr : i*δ ≤ R) {b : Nat} (hl : r*p ≤ b+δ) (hu : b ≤ r*p+δ) :
    A ≤ d*i*(r*k+b) ∧ d*i*(r*k+b) ≤ B := by
  have lo := w.lo
  have hi := w.hi
  have lb := Nat.mul_le_mul_left (d*i) hl
  have ub := Nat.mul_le_mul_left (d*i) hu
  have step := Nat.mul_le_mul_left d hr
  rw [Nat.mul_add, ← Nat.mul_assoc (d*i), Nat.mul_assoc d i r, he, Nat.mul_assoc d i δ] at lb ub
  rw [Nat.mul_add (d*M)] at lo hi
  rw [Nat.mul_add, ← Nat.mul_assoc (d*i),Nat.mul_assoc d i r,he]
  omega

private theorem Window.residue (w : Window q A B d M R k p) (he : i*r = M)
    (hi : ¬5 ∣ i) {b : Nat} (hb : b%5 = (r*p)%5) :
    (r*k+b)%5 = phase q (d*i)%5 := by
  have e : (i*(r*k+b))%5 = (i*phase q (d*i))%5 := by
    rw [Nat.mul_mod, Nat.add_mod (r*k) b, hb, ← Nat.add_mod, ← Nat.mul_add,
      ← Nat.mul_mod, ← Nat.mul_assoc,he,w.aligned,phase_mul _ _ _ hi]
  rw [Nat.mul_mod,Nat.mul_mod i (phase _ _)] at e
  rcases (by omega : i%5 = 1 ∨ i%5 = 2 ∨ i%5 = 3 ∨ i%5 = 4) with h|h|h|h <;>
    rw [h] at e <;> omega

theorem DenseAt.near (h : DenseAt u v q A B (d*i)) (w : Window q A B d M R k p)
    (e : i*r = M ∧ i*δ ≤ R ∧ ¬5 ∣ i) : NearDense u v k r p δ := by
  intro b hb
  obtain ⟨lo,hi⟩ := w.inside e.1 e.2.1 hb.2.1 hb.2.2
  unfold P
  rw [← Nat.add_assoc]
  exact h _ (w.residue e.1 e.2.2 hb.1) lo hi

theorem DryAt.near (h : DryAt u v q A B (d*i)) (w : Window q A B d M R k p)
    (e : i*r = M ∧ i*δ ≤ R ∧ ¬5 ∣ i) : NearDry u v k r p δ := by
  intro b hb
  obtain ⟨lo,hi⟩ := w.inside e.1 e.2.1 hb.2.1 hb.2.2
  exact h _ (w.residue e.1 e.2.2 hb.1) lo hi

/-- All three conditions are finite local obstructions. The statement
uses a common margin for the two shorter tests. -/
structure Rules (u v : Nat) : Prop where
  star : Rank.Star u v
  third : ∀ {q A B d : Nat}, DenseAt u v q A B d → 0 < d → A+d*1000 ≤ B →
    DenseAt u v q A B (d*3) → False
  half : ∀ {q A B d : Nat}, DenseAt u v q A B d → 0 < d → A+d*1000 ≤ B →
    DenseAt u v q A B (d*2) → DryAt u v q A B (d*3) → False
  forbidden : ∀ {q A B d : Nat}, 0 < d → A+d*17280 ≤ B →
    DryAt u v q A B (d*1) → DenseAt u v q A B (d*2) → DryAt u v q A B (d*3) →
    DryAt u v q A B (d*4) → DryAt u v q A B (d*6) → DryAt u v q A B (d*8) →
    DenseAt u v q A B (d*9) → DenseAt u v q A B (d*12) → DenseAt u v q A B (d*16) →
    DryAt u v q A B (d*18) → DryAt u v q A B (d*24) → DryAt u v q A B (d*36) →
    DenseAt u v q A B (d*54) → False

end IMark.Long.FirstGrid
