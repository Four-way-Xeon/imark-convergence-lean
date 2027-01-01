import IMark.Research.SmoothAutomatic

/-!
# Linear recurrence from simultaneous returns on smooth rectangles

Every positive block in a finite digit sequence has a representative
near the origin. Two adjacent prefix states suffice even when the block
crosses a boundary. Together with simultaneous prefix returns, this
gives a linear upper bound for the gap between copies of any block.
-/

namespace IMark.Long.SmoothPrefix

open Complexity

/-- Every positive block has another occurrence starting in a prescribed
interval. The constant does not depend on either block location. -/
def Linear (P : Nat → Prop) := ∃ C, 0 < C ∧ ∀ L, 0 < L → ∀ m, 0 < m →
  ∀ A, ∃ t, A < t ∧ t ≤ A+C*L ∧ ∀ i, i < L → (P (m+i) ↔ P (t+i))

/-- Arbitrarily large rectangles of common returns, with the centre
constrained to be a multiple of any prescribed positive integer B. -/
def Many (P : Nat → Prop) := ∀ B, 0 < B → ∀ W D A, ∃ x, A < x ∧
  ∀ i j, i ≤ D → j ≤ D → ∀ t, 0 < t → t < W → (P (B*(2^i*3^j*x)+t) ↔ P t)

variable {b x y k L : Nat} {P : Nat → Prop}

theorem Linear.mismatch (h : Linear P)
    (aper : ∀ p, 0 < p → ∃ m, 0 < m ∧ ¬ (P m ↔ P (m+p))) :
    ∃ C, 0 < C ∧ ∀ p, 0 < p → ∀ A, ∃ t, A < t ∧ t ≤ A+C*p ∧ ¬ (P t ↔ P (t+p)) := by
  obtain ⟨C,pos,recurs⟩ := h
  refine ⟨2*C,by omega,?_⟩
  intro p hp A
  obtain ⟨m,hm,ne⟩ := aper p hp
  obtain ⟨t,l,r,e⟩ := recurs (p+1) (by omega) _ hm A
  refine ⟨t,l,?_,fun same => ne ((e 0 (by omega)).trans (same.trans (e p (by omega)).symm))⟩
  rw [Nat.mul_succ] at r
  have := Nat.le_mul_of_pos_right C hp
  rw [Nat.mul_assoc]
  omega

namespace Code

variable (C : Code b) (hb : 1 < b)
    (output : ∀ x y, 0 < x → 0 < y → C.key x = C.key y → (P x ↔ P y))

private theorem paired :
    ∃ R, ∀ x, 0 < x → ∃ y, 0 < y ∧ y ≤ R ∧
      C.key x = C.key y ∧ C.key (x+1) = C.key (y+1) := by
  let tag := fun x => C.key x + C.size*C.key (x+1)
  have cap (x : Nat) : tag x < C.size*C.size := pair_lt (C.small _) (C.small _)
  let Q (n R : Nat) := ∀ x, 0 < x → tag x < n → ∃ y, 0 < y ∧ y ≤ R ∧ tag x = tag y
  have finite (n : Nat) : ∃ R, Q n R := by
    induction n with
    | zero => exact ⟨0,by intro x hx bad; omega⟩
    | succ n ih =>
      obtain ⟨R,choose⟩ := ih
      by_cases yes : ∃ x, 0 < x ∧ tag x = n
      · obtain ⟨z,hz,h⟩ := yes
        refine ⟨R+z,?_⟩
        intro x hx lt
        by_cases e : tag x = n
        · exact ⟨z,hz,by omega,e.trans h.symm⟩
        obtain ⟨y,hy,le,eq⟩ := choose _ hx (by omega)
        exact ⟨y,hy,by omega,eq⟩
      · refine ⟨R,?_⟩
        intro x hx lt
        have ne : tag x ≠ n := fun e => yes ⟨x,hx,e⟩
        exact choose _ hx (by omega)
  obtain ⟨R,choose⟩ := finite (C.size*C.size)
  refine ⟨R,?_⟩
  intro x hx
  obtain ⟨y,hy,le,e⟩ := choose x hx (cap x)
  exact ⟨y,hy,le,pair_unique (C.small x) (C.small y) e⟩

include hb output

private theorem initial :
    ∃ R, ∀ k m, 0 < m → ∃ r, 0 < r ∧ r ≤ R*b^k ∧
      ∀ i, i < b^k → (P (m+i) ↔ P (r+i)) := by
  obtain ⟨R,take⟩ := C.paired
  refine ⟨R+1,?_⟩
  intro k m hm
  let W := b^k
  have pw : 0 < W := Nat.pow_pos (by omega)
  by_cases short : m < W
  · refine ⟨m,hm,?_,fun _ _ => Iff.rfl⟩
    rw [Nat.succ_mul]
    change m ≤ R*W+W
    omega
  let x := m/W
  let t := m%W
  have px : 0 < x := Nat.div_pos (by omega : W ≤ m) pw
  have part : m = W*x+t := (Nat.div_add_mod m W).symm
  have low : t < W := Nat.mod_lt _ pw
  obtain ⟨y,py,le,h,h'⟩ := take x px
  refine ⟨W*y+t,Nat.add_pos_left (Nat.mul_pos pw py) _,?_,?_⟩
  · rw [Nat.succ_mul,Nat.mul_comm R]
    have := Nat.mul_le_mul_left W le
    change W*y+t ≤ W*R+W
    omega
  intro i hi
  change i < W at hi
  rw [part,Nat.add_assoc,Nat.add_assoc]
  by_cases fits : t+i < W
  · exact output _ _ (Nat.add_pos_left (Nat.mul_pos pw px) _)
      (Nat.add_pos_left (Nat.mul_pos pw py) _) (C.append x y px py h k _ fits)
  have e (z) : W*z+(t+i) = W*(z+1)+(t+i-W) := by rw [Nat.mul_succ]; omega
  rw [e x,e y]
  exact output _ _ (Nat.add_pos_left (Nat.mul_pos pw (Nat.succ_pos x)) _)
    (Nat.add_pos_left (Nat.mul_pos pw (Nat.succ_pos y)) _)
    (C.append _ _ (Nat.succ_pos x) (Nat.succ_pos y) h' k _ (by change _ < W; omega))

private theorem opening (many : Many P) :
    ∃ H, ∀ k A, ∃ t, A < t ∧ t ≤ A+H*b^k ∧
      ∀ i, 0 < i → i < b^k → (P (t+i) ↔ P i) := by
  obtain ⟨L,get⟩ := C.hit hb
  refine ⟨2*b^L,?_⟩
  intro k A
  have pos : 0 < b^k := Nat.pow_pos (by omega)
  let W := b^k*b^L
  let p := A/W+1
  have pw : 0 < W := Nat.mul_pos pos (Nat.pow_pos (by omega))
  let Q (x) := ∀ i, 0 < i → i < b^k → (P (b^k*x+i) ↔ P i)
  have closed (x y) (hx : 0 < x) (hy : 0 < y) (eq : C.key x = C.key y) (h : Q y) : Q x :=
    fun i hi lt => (output _ _ (Nat.add_pos_left (Nat.mul_pos pos hx) _)
      (Nat.add_pos_left (Nat.mul_pos pos hy) _) (C.append x y hx hy eq k i lt)).trans (h i hi lt)
  obtain ⟨s,hs,h⟩ := get Q closed (many _ pos (b^k)) p (Nat.succ_pos _)
  refine ⟨b^k*(b^L*p+s),?_,?_,h⟩
  · have hi : A < W*p := Nat.lt_mul_div_succ A pw
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  · have low : W*p ≤ A+W := by
      unfold p
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have extra : b^k*s ≤ W := Nat.mul_le_mul_left _ (Nat.le_of_lt hs)
    rw [Nat.mul_add,← Nat.mul_assoc,show 2*b^L*b^k = W+W by unfold W; rw [← Nat.two_mul]; ac_rfl]
    change W*p + b^k*s ≤ _
    omega

omit output C in
private theorem scale (hp : 0 < L) : ∃ k, L ≤ b^k ∧ b^k ≤ b*L := by
  suffices aux : ∀ n, L ≤ b^n → ∃ k, L ≤ b^k ∧ b^k ≤ b*L from
    aux L (Nat.le_of_lt (Nat.lt_pow_self hb))
  intro n
  induction n with
  | zero =>
    intro h
    exact ⟨0,h,by rw [Nat.pow_zero]; exact Nat.mul_pos (by omega) hp⟩
  | succ n ih =>
    intro h
    by_cases small : L ≤ b^n
    · exact ih small
    exact ⟨n+1,h,by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)⟩

theorem linear (many : Many P) : Linear P := by
  obtain ⟨R,take⟩ := C.initial hb output
  obtain ⟨H,repeatAt⟩ := C.opening hb output many
  let d := R+1
  let K := (H*b^d+R)*b
  refine ⟨K+1,by omega,?_⟩
  intro L hp m hm A
  obtain ⟨k,lo,hi⟩ := scale hb hp
  obtain ⟨r,pr,lr,matchAt⟩ := take k m hm
  obtain ⟨t,pt,lt,opening⟩ := repeatAt (d+k) A
  have sz : (R+1)*b^k ≤ b^(d+k) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_pow_self hb))
  refine ⟨t+r,by omega,?_,?_⟩
  · rw [Nat.pow_add] at lt
    have eq : (H*b^d+R)*b^k = H*(b^d*b^k)+R*b^k := by rw [Nat.add_mul,Nat.mul_assoc]
    have cap : (H*b^d+R)*b^k ≤ K*L := by
      unfold K
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hi
    rw [eq] at cap
    rw [Nat.succ_mul]
    omega
  · intro i e
    rw [Nat.succ_mul] at sz
    rw [Nat.add_assoc t]
    exact (matchAt i (by omega)).trans (opening _ (by omega) (by omega)).symm

end Code
end IMark.Long.SmoothPrefix
