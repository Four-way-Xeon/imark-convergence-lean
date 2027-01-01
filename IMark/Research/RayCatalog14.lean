import IMark.Research.RaySources14
import IMark.Research.SparseWaves14
import IMark.Research.SparseWavesCount

/-!
# All finite primitive odd catalogues are realizable

After removing factors of three the primitive labels are odd.
Starting each centre at 45*r makes its residue either 45 or 135
modulo 180. Both are covered by the earlier Four.Family response.
-/

namespace IMark.Long.SparseWaves.RayCode14

open Four (hit)

variable {S T : Nat → Prop} {f : Nat → Nat} {a m n r x : Nat}

structure Catalog (S : Nat → Prop) (m : Nat) : Prop where
  bound : ∀ r, S r → r ≤ m
  primitive : ∀ r, S r → ¬ 3 ∣ r
  odd : ∀ r, S r → ¬ 2 ∣ r

def events (S : Nat → Prop) (x : Nat) := ∃ r, S r ∧ Ray (45*r) x

def Models (S : Nat → Prop) (Z : Nat → Prop) :=
  ∃ b, ∀ x, b ≤ x → (Z x ↔ hit (events S) x)

theorem Catalog.family (h : Catalog S m) : Four.Family (events S) where
  shape x hx := by
    obtain ⟨r,hr,j,rfl⟩ := hx
    have := h.odd _ hr
    induction j with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul]
      have : r%4=1 ∨ r%4=3 := by omega
      rcases this with e | e <;> omega
    | succ j ih =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      rcases ih with e | e | e <;> omega
  next x hx := by
    obtain ⟨r,hr,j,rfl⟩ := hx
    exact ⟨r,hr,j+1,by rw [Nat.pow_succ',Nat.mul_assoc]⟩

theorem Catalog.no_drop (h : Catalog S m) (hx : 45*m ≤ x) :
    ¬ Four.dropAt (events S) x := by
  rintro ⟨⟨r,hr,j,e⟩,no⟩
  cases j with
  | zero =>
    have := h.bound _ hr
    rw [Nat.pow_zero,Nat.one_mul] at e
    omega
  | succ j =>
    apply no
    exact ⟨r,hr,j,by rw [e,Nat.pow_succ',Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]⟩

theorem Catalog.read (h : Catalog S m) (hr : ¬ 3 ∣ r) (j : Nat) :
    hit (events S) (3^j*(45*r)-2) ↔ S r := by
  have pos := Nat.le_mul_of_pos_left (45*r) (Nat.pow_pos (by decide : 0 < 3) (n := j))
  have d : 45 ∣ 3^j*(45*r) := by rw [Nat.mul_left_comm]; exact Nat.dvd_mul_right _ _
  simp only [hit,show (3^j*(45*r)-2)%5=3 by omega,show 3^j*(45*r)-2+2=3^j*(45*r) by omega]
  simp
  constructor
  · rintro ⟨s,hs,t⟩
    have e := unique_part (by decide : 0 < 45) hr (h.primitive _ hs) ⟨j,rfl⟩ t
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
  let j := a+b+2
  let x := 3^j*(45*r)-2
  have high : a+b ≤ x := by
    have := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
    have := Nat.le_mul_of_pos_right (3^j) (by omega : 0 < 45*r)
    unfold x j at *
    omega
  exact (h.read d j).symm.trans (((p x (by omega)).symm.trans (w x (by omega))).trans
    (q.read d j))

theorem updated (hn : 4 ≤ n)
    (p : f n = mex ((moves 1 4 n).map f)) :
    f n = 0 ↔ Free 1 4 (fun x => f x = 0) n := by
  rw [p,mex_eq_zero_iff]
  simp [moves,IMark.moves,show 1 ≤ n by omega,hn,divisions,Free,eq_comm]
  <;> grind

/-- Preserve a genuine prefix and use a finite binary edit before
the complete numerical recurrence resumes. -/
theorem Catalog.realize (h : Catalog S m) (a : Nat) :
    let M := max (3*a+4) (45*m)
    ∃ f, (∀ n, n < a → f n = value 1 4 n) ∧
      (∀ n, a ≤ n → n < M → f n ≤ 1) ∧ SelfTail 1 4 M f ∧
      ∀ n, a ≤ n → (f n = 0 ↔ hit (events S) n) := by
  dsimp only
  apply h.family.response.restart_exists (by decide) (by decide) _ _ (by omega) (by omega)
  exact fun _ hx => h.no_drop (by omega)

end IMark.Long.SparseWaves.RayCode14
