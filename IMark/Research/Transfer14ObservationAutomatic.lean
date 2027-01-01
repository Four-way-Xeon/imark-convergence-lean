import IMark.Research.Transfer14ObservationCopy
import IMark.Research.SmoothAutomatic

/-!
# From one sampled bit to recurrence of every positive prefix

Each extra layer doubles the copied positive word. Under the one-bit
rectangle hypothesis the opening therefore returns simultaneously at
any prescribed finite collection of smooth multiples. If a digit
machine also recognizes zeros, these returns have bounded gaps for
every fixed length. The shortest observed resets then yield a uniform
bound for the full values.
-/

namespace IMark.Long.Rank.Observation

open Complexity

variable {u v k b N : Nat} {f : Nat → Nat}

def Deep (u v : Nat) := ∀ k, ∃ x, 0 < x ∧ Rectangle u v x k

def Many (P : Nat → Prop) : Prop :=
  ∀ D A, ∃ x, A < x ∧ ∀ i j, i ≤ D → j ≤ D → P (2^i*3^j*x)

theorem Deep.prefixes (h : Deep u v) (g : Star u v) (L : Nat) :
    Many (fun x => Prefix u v x L) := by
  intro D A
  let r := L+A
  obtain ⟨x,hx,m⟩ := h (D+r)
  let y := 2^(r+1)*3^r*x
  have cap : L ≤ 2^r*v := by
    have h₀ := Nat.lt_pow_self (n := r) (by decide : 1 < 2)
    have h₁ := Nat.le_mul_of_pos_right (2^r) (show 0 < v by have := g.pos; omega)
    unfold r at *
    omega
  have hy : A < y := by
    have h₀ := Nat.lt_pow_self (n := r+1) (by decide : 1 < 2)
    have h₁ := Nat.le_mul_of_pos_right (2^(r+1)) (Nat.pow_pos (by decide : 0 < 3) (n := r))
    have h₂ := Nat.le_mul_of_pos_right (2^(r+1)*3^r) hx
    unfold y r at *
    omega
  refine ⟨y,hy,?_⟩
  intro i j hi hj
  have frame : Rectangle u v (2^i*3^j*x) r := by
    intro a c ha hc
    have z := m (i+a) (j+c) (by omega) (by omega)
    rwa [show 2^a*3^c*(2^i*3^j*x) = 2^(i+a)*3^(j+c)*x by
      rw [Nat.pow_add,Nat.pow_add]; ac_rfl]
  rw [show 2^i*3^j*y = 2^(r+1)*3^r*(2^i*3^j*x) by unfold y; ac_rfl]
  exact fun t ht le => frame.copy g t ht (Nat.le_trans le cap)

theorem deep_iff (g : Star u v) :
    Deep u v ↔ Many (Returns u v) := by
  constructor
  · exact fun h => h.prefixes g (span u)
  intro h k
  obtain ⟨x,hx,m⟩ := h (k+1) 0
  refine ⟨x,hx,?_⟩
  intro i j hi hj
  have s : 0 < 3-u ∧ 3-u ≤ span u ∧ value u v (3-u) = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  exact (m i j hi (by omega) _ s.1 s.2.1).mpr s.2.2

theorem Deep.pointwise (h : Deep u v) (g : Star u v) : Pointwise u v := by
  apply pointwise_of_returns g
  intro a
  obtain ⟨x,hx,ret⟩ := (deep_iff g).mp h 0 a
  exact ⟨x,by omega,by simpa using ret 0 0 (by decide) (by decide)⟩

private def pack (M : DigitMachine b N f) (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (M.state (x+k)).val + N*pack M x k

private theorem pack_lt (M : DigitMachine b N f) (x k : Nat) : pack M x k < N^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,Nat.pow_succ,Nat.mul_comm (N^k) N]
    exact pair_lt (M.state (x+k)).isLt ih

private theorem pack_iff (M : DigitMachine b N f) (x y k : Nat) :
    pack M x k = pack M y k ↔ ∀ j, j < k → M.state (x+j) = M.state (y+j) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,pack]
    constructor
    · intro e j hj
      obtain ⟨a,c⟩ := pair_unique (M.state (x+k)).isLt (M.state (y+k)).isLt e
      by_cases last : j = k
      · subst j
        exact Fin.ext a
      exact ih.mp c j (by omega)
    intro h
    rw [h k (by omega),ih.mpr (fun j hj => h j (by omega))]

private theorem window_code (M : DigitMachine b N f) (hb : 1 < b) (w : Nat) :
    ∃ C : SmoothPrefix.Code b, ∀ x y, 0 < x → 0 < y → C.key x = C.key y →
      ∀ j, j < w → f (x+j) = f (y+j) := by
  have step (x y : Nat) (hx : 0 < x) (hy : 0 < y) (same : pack M x w = pack M y w)
      (k t : Nat) (ht : t < b^k) :
      pack M (b^k*x+t) w = pack M (b^k*y+t) w := by
    apply (pack_iff M _ _ _).mpr
    intro j hj
    have pos : 0 < b^k := Nat.pow_pos (by omega)
    have lt : (t+j)/b^k < w := by
      rw [Nat.div_lt_iff_lt_mul pos]
      have := Nat.le_mul_of_pos_right j pos
      have h₁ := Nat.mul_le_mul_right (b^k) hj
      rw [Nat.succ_mul] at h₁
      omega
    have eq (z : Nat) : b^k*z+t+j = b^k*(z+(t+j)/b^k)+(t+j)%b^k := by
      rw [Nat.mul_add,Nat.add_assoc (b^k*z),Nat.add_assoc,Nat.div_add_mod]
    rw [eq x,eq y]
    exact M.append_digits hb (Nat.add_pos_left hx _) (Nat.add_pos_left hy _) ((pack_iff M x y w).mp same _ lt)
      (Nat.mod_lt _ pos)
  refine ⟨⟨N^w,fun x => pack M x w,fun x => pack_lt M x w,step⟩,?_⟩
  intro x y hx hy same j hj
  rw [M.correct _ (by omega : 0 < x+j),M.correct _ (by omega : 0 < y+j),
    (pack_iff M x y w).mp same j hj]

/-- A finite-window test on automatic outputs that succeeds at
arbitrarily late smooth rectangles succeeds with bounded gaps. -/
theorem bounded_windows (M : DigitMachine b N f) (hb : 1 < b) (w : Nat)
    (P : Nat → Prop)
    (local_test : ∀ x y, 0 < x → 0 < y → (∀ j, j < w → f (x+j) = f (y+j)) → P y → P x)
    (many : Many P) : ∃ C, ∀ A, ∃ x, A ≤ x ∧ x ≤ A+C ∧ P x := by
  obtain ⟨D,reads⟩ := window_code M hb w
  obtain ⟨L,get⟩ := D.hit hb
  refine ⟨2*b^L,?_⟩
  intro A
  let p := A/b^L+1
  have pos : 0 < b^L := Nat.pow_pos (by omega)
  obtain ⟨s,hs,ok⟩ := get P (fun x y hx hy e => local_test x y hx hy (reads x y hx hy e))
    many p (Nat.succ_pos _)
  have lo : A < b^L*p := Nat.lt_mul_div_succ A pos
  have hi : b^L*p ≤ A+b^L := by
    unfold p
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  exact ⟨_,by omega,by omega,ok⟩

theorem Deep.recurrent (h : Deep u v) (g : Star u v)
    (M : DigitMachine b N f) (hb : 1 < b) (reads : ∀ n, value u v n = 0 ↔ f n = 0)
    (L : Nat) : ∃ C, ∀ A, ∃ x, A ≤ x ∧ x ≤ A+C ∧ Prefix u v x L := by
  apply bounded_windows M hb (L+1) _ _ (h.prefixes g L)
  intro x y _ _ e p t ht le
  exact (show value u v (x+t) = 0 ↔ value u v (y+t) = 0 by
    rw [reads,reads,e t (by omega)]).trans (p t ht le)

theorem Deep.uniform (h : Deep u v) (g : Star u v)
    (M : DigitMachine b N f) (hb : 1 < b) (reads : ∀ n, value u v n = 0 ↔ f n = 0) :
    ∃ c, PaperBound u v c := by
  obtain ⟨C,hits⟩ := h.recurrent g M hb reads (span u)
  exact ⟨_,uniform_of_returns g (c := C) hits⟩

end IMark.Long.Rank.Observation
