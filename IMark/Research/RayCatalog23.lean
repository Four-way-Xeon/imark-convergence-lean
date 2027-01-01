import IMark.Research.RayShape23
import IMark.Research.SparseWavesCount

/-!
# Realizing and reading finite sets of ternary rays

The labels have all factors of three removed. The only exclusion
between distinct labels is a ratio of two. In particular a ratio of
eight is allowed. Distinct sets remain distinguishable arbitrarily late.
-/

namespace IMark.Long.SparseWaves.RayCode23

variable {E S T : Nat → Prop} {f : Nat → Nat} {a b m n r s x : Nat}

/-- A finite set of primitive labels with no adjacent powers of two. -/
structure Catalog (S : Nat → Prop) (m : Nat) : Prop where
  bound : ∀ r, S r → r ≤ m
  primitive : ∀ r, S r → ¬ 3 ∣ r
  apart : ∀ r, S r → ¬ S (2*r)

/-- Starting at 90*r ensures that distinct exceptional centres in
the formula are separated even at the beginning of the model. -/
def events (S : Nat → Prop) (x : Nat) := ∃ r, S r ∧ Ray (90*r) x

def Models (S : Nat → Prop) (Z : Nat → Prop) :=
  ∃ b, ∀ x, b ≤ x → (Z x ↔ hit (events S) x)

theorem Catalog.family (h : Catalog S m) : Family (events S) (90*m) where
  shape x hx := by
    obtain ⟨s,hs,j,rfl⟩ := hx
    have := h.primitive _ hs
    rw [Nat.mul_left_comm]
    refine ⟨Nat.dvd_mul_right _ _,?_⟩
    have le := Nat.le_mul_of_pos_left s (Nat.pow_pos (by decide : 0 < 3) (n := j))
    omega
  next x hx := by
    obtain ⟨s,hs,j,rfl⟩ := hx
    exact ⟨s,hs,j+1,by rw [Nat.pow_succ',Nat.mul_assoc]⟩
  prev x hbig hx := by
    obtain ⟨s,hs,j,rfl⟩ := hx
    cases j with
    | zero =>
      have := h.bound _ hs
      simp only [Nat.pow_zero,Nat.one_mul] at hbig
      omega
    | succ j =>
      exact ⟨s,hs,j,by rw [Nat.pow_succ',Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 3)]⟩
  separate x hx hy := by
    obtain ⟨s,hs,j,rfl⟩ := hx
    obtain ⟨t,ht,e⟩ := hy
    have := h.primitive _ hs
    have eq := unique_part (r := 2*s) (by decide : 0 < 90)
      (by omega) (h.primitive _ ht) ⟨j,by rw [Nat.mul_left_comm 2,
        Nat.mul_left_comm 2 90]⟩ e
    exact h.apart _ hs (eq.symm ▸ ht)

theorem Catalog.read (h : Catalog S m) (hr : ¬ 3 ∣ r) (j : Nat) :
    hit (events S) (3^j*(90*r)-1) ↔ S r := by
  have pos := Nat.le_mul_of_pos_left (90*r) (Nat.pow_pos (by decide : 0 < 3) (n := j))
  have d : 90 ∣ 3^j*(90*r) := by rw [Nat.mul_left_comm]; exact Nat.dvd_mul_right _ _
  rw [four _ (by omega),show 3^j*(90*r)-1+1=3^j*(90*r) by omega,
      h.family.left_pure (by omega)]
  constructor
  · rintro ⟨s,hs,t⟩
    have e := unique_part (by decide : 0 < 90) hr (h.primitive _ hs) ⟨j,rfl⟩ t
    exact e.symm ▸ hs
  · exact fun e => ⟨r,e,j,rfl⟩

theorem Catalog.identify {Z : Nat → Prop} (h : Catalog S m) (q : Catalog T n)
    (p : Models S Z) (w : Models T Z) : S = T := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,w⟩ := w
  funext r
  apply propext
  by_cases d : 3 ∣ r
  · exact iff_of_false (fun t => h.primitive _ t d) (fun t => q.primitive _ t d)
  let j := a+b+1
  let x := 3^j*(90*r)-1
  have high : a+b ≤ x := by
    have := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
    have := Nat.le_mul_of_pos_right (3^j) (by omega : 0 < 90*r)
    unfold x j at *
    omega
  exact (h.read d j).symm.trans (((p x (by omega)).symm.trans (w x (by omega))).trans
    (q.read d j))

theorem updated (hn : 3 ≤ n)
    (p : f n = mex ((moves 2 3 n).map f)) :
    f n = 0 ↔ Free 2 3 (fun x => f x = 0) n := by
  rw [p,mex_eq_zero_iff]
  simp [moves,IMark.moves,show 2 ≤ n by omega,hn,divisions,Free,eq_comm]
  <;> grind

open scoped Classical in
/-- Preserve any prescribed genuine initial segment. A finite binary
segment then realizes the entire specified outcome tail, with full mex
updates from the explicit threshold on. -/
theorem Family.realize (h : Family E b) (a N : Nat) (wide : 3*a+3 ≤ N)
    (late : b+10 ≤ N) :
    ∃ f, (∀ n, n < a → f n = value 2 3 n) ∧
      (∀ n, a ≤ n → n < N → f n ≤ 1) ∧ SelfTail 2 3 N f ∧
      ∀ n, a ≤ n → (f n = 0 ↔ hit E n) := by
  let seed := fun n => if n < a then value 2 3 n else if hit E n then 0 else 1
  let f := restart 2 3 N seed
  have step : SelfTail 2 3 N f := restart_tail 2 3 N seed
  have small (n : Nat) (hn : n < N) : f n = seed n := by
    unfold f
    rw [restart,ite_eq_left hn]
  refine ⟨f,?_,?_,step,?_⟩
  · intro n hn
    simp [small n (by omega),seed,hn]
  · intro n hn lt
    rw [small n lt]
    simp only [seed,ite_eq_right (show ¬ n < a by omega)]
    split <;> omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases lt : n < N
    · simp [small n lt,seed,show ¬ n < a by omega]
    rw [updated (by omega) (step n (by omega)),h.law (by omega)]
    simp only [Free,ih (n-2) (by omega) (by omega),ih (n-3) (by omega) (by omega),
      ih (n/2) (by omega) (by omega),ih (n/3) (by omega) (by omega)]

theorem Catalog.realize (h : Catalog S m) (a : Nat) :
    ∃ f, (∀ n, n < a → f n = value 2 3 n) ∧
      SelfTail 2 3 (max (3*a+3) (90*m+10)) f ∧
      ∀ n, a ≤ n → (f n = 0 ↔ hit (events S) n) := by
  obtain ⟨f,p,_,q,w⟩ := h.family.realize a _ (Nat.le_max_left _ (90*m+10)) (Nat.le_max_right _ _)
  exact ⟨f,p,q,w⟩

end IMark.Long.SparseWaves.RayCode23
