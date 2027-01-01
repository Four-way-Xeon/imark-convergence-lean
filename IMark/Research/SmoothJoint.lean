import IMark.Research.SmoothAutomatic

/-!
# A finite code for the simultaneous states at finitely many multiples

For 1 ≤ d ≤ D we keep the state at d*x and every possible carry
d*x+s, 0 ≤ s < D. A suffix t of length k updates the carry by taking
the quotient and remainder of d*t+s modulo b^k. Thus the code is
itself a finite congruence on positive prefixes.
-/

namespace IMark.Long.SmoothPrefix

open Complexity

variable {b N x y i j k d : Nat} {f : Nat → Nat}

private def Packed (R : Nat → Nat → Prop) :=
  ∃ n, ∃ tag : Nat → Nat, (∀ x, tag x < n) ∧ ∀ x y, tag x = tag y ↔ R x y

private theorem Packed.both {R S : Nat → Nat → Prop} (h : Packed R) (g : Packed S) :
    Packed (fun x y => R x y ∧ S x y) := by
  obtain ⟨m,a,ha,eq⟩ := h
  obtain ⟨n,c,hc,same⟩ := g
  refine ⟨m*n,fun t => a t+m*c t,fun t => pair_lt (ha t) (hc t),?_⟩
  intro i j
  dsimp only
  rw [← eq,← same]
  constructor
  · exact pair_unique (ha i) (ha j)
  · rintro ⟨e,h⟩
    rw [e,h]

private theorem Packed.vector (L : Nat) {R : Nat → Nat → Nat → Prop}
    (each : ∀ i, Packed (R i)) : Packed (fun x y => ∀ i, i < L → R i x y) := by
  induction L with
  | zero => exact ⟨1,fun _ => 0,by simp,by simp⟩
  | succ L ih =>
    obtain ⟨n,t,small,eq⟩ := ih.both (each L)
    refine ⟨n,t,small,?_⟩
    intro x y
    rw [eq]
    constructor
    · rintro ⟨g,h⟩ i hi
      by_cases e : i = L
      · rwa [e]
      exact g _ (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega),h L (by omega)⟩

private theorem carry (B D : Nat) (pos : 0 < B) (hi : i < D) (hj : j < D)
    (t : Nat) (ht : t < B) :
    ((i+1)*t+j)/B < D ∧
      ∀ x, (i+1)*(B*x+t)+j =
        B*((i+1)*x+((i+1)*t+j)/B)+((i+1)*t+j)%B := by
  constructor
  · rw [Nat.div_lt_iff_lt_mul pos]
    have lo := Nat.mul_le_mul_right t (show i+1 ≤ D by omega)
    have up := Nat.mul_le_mul_left D ht
    rw [Nat.mul_succ] at up
    omega
  intro x
  rw [Nat.mul_add (i+1),Nat.mul_add B,Nat.add_assoc (B*((i+1)*x)),Nat.div_add_mod]
  ac_rfl

/-- Appending the same suffix at every tested multiple preserves
the output. The size and the key do not depend on the suffix length. -/
theorem joint_code (M : DigitMachine b N f) (hb : 1 < b) (D : Nat) :
    ∃ C : Code b, ∀ x y, 0 < x → 0 < y → C.key x = C.key y →
      ∀ d, 0 < d → d ≤ D → ∀ k t, t < b^k →
        f (b^k*(d*x)+t) = f (b^k*(d*y)+t) := by
  let R (x y : Nat) := ∀ i, i < D → ∀ s, s < D →
    M.state ((i+1)*x+s) = M.state ((i+1)*y+s)
  have finite : Packed R := by
    apply Packed.vector
    intro i
    apply Packed.vector
    intro s
    exact ⟨N,fun x => (M.state ((i+1)*x+s)).val,fun _ => Fin.isLt _,fun _ _ => Fin.ext_iff.symm⟩
  obtain ⟨n,tag,small,eq⟩ := finite
  have step (x y : Nat) (hx : 0 < x) (hy : 0 < y) (same : tag x = tag y)
      (k t : Nat) (ht : t < b^k) : tag (b^k*x+t) = tag (b^k*y+t) := by
    apply (eq _ _).mpr
    intro i hi s hs
    have pos : 0 < b^k := Nat.pow_pos (by omega)
    obtain ⟨num,conv⟩ := carry _ _ pos hi hs t ht
    rw [conv x,conv y]
    exact M.append_digits hb (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) hx) _)
      (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) hy) _)
      ((eq _ _).mp same i hi _ num) (Nat.mod_lt _ pos)
  refine ⟨⟨n,tag,small,step⟩,?_⟩
  intro x y hx hy same d hd le k t ht
  have h := (eq x y).mp same (d-1) (by omega) 0 (by omega)
  rw [Nat.sub_add_cancel hd,Nat.add_zero,Nat.add_zero] at h
  exact M.aligned_blocks hb (Nat.mul_pos hd hx) (Nat.mul_pos hd hy) h ht

end IMark.Long.SmoothPrefix
