import IMark.Research.GrowthMean

/-!
# A one-bit test at shifted smooth multiples

A local certificate can be reduced to a single losing heap per vertex,
always at offset u. One may even allow a free choice between offsets u
and v at each vertex. Conversely, large weights give simultaneous exact
samples of the ordinary period-five outcome on every prescribed finite
interval at all vertices. The sample is relative to each vertex and
does not require its absolute residue modulo five to be zero.
-/

namespace IMark.Long.GrowthSquare

open GrowthWeight Density Tracks
open Rank (Star)

variable {u v x a D A B h L N i j k t : Nat}

/-- A family of simultaneous tests at all smooth multiples in
a square of exponents. -/
def Everywhere (P : Nat → Prop) (x N : Nat) :=
  ∀ i j, i < N → j < N → P (place x i j)

def Thick (P : Nat → Prop) :=
  ∀ N, ∃ x, 0 < x ∧ Everywhere P x N

def Hit (u v s x : Nat) := value u v (x+s) = 0

def Either (u v x : Nat) := Hit u v u x ∨ Hit u v v x

/-- The reference phase is the beginning of the sample. -/
def Ordinary (u v L x : Nat) :=
  ∀ t, t ≤ L → (value u v (x+t) = 0 ↔ t%5 = u ∨ t%5 = v)

theorem Thick.mono {P Q : Nat → Prop} (hp : Thick P) (h : ∀ n, P n → Q n) : Thick Q := by
  intro N
  obtain ⟨x,hx,all⟩ := hp N
  exact ⟨x,hx,fun _ _ hi hj => h _ (all _ _ hi hj)⟩

/-- A zero at either of the two successors excludes a zero here. -/
theorem Either.nonzero (g : Star u v) (e : Either u v x) : value u v x ≠ 0 := by
  intro z
  exact e.elim (fun a => add_u_ne g.pos.1 z a)
    (fun b => add_v_ne (Nat.lt_trans g.pos.1 g.pos.2) z b)

theorem clear_of_either (g : Star u v) (all : Everywhere (Either u v) x (k+1)) :
    Grid.Clear u v (place x k k) k := by
  intro i j ij
  rw [divide x (by omega) (by omega)]
  exact Either.nonzero g (all _ _ (by omega) (by omega))

theorem unbounded_of_either (g : Star u v) (all : Thick (Either u v)) :
    OffsetGrid.Unbounded u v := by
  apply OffsetGrid.deep_iff_unbounded.mp
  apply (OffsetGrid.deep_iff_exact g.pos.1 g.pos.2 (by unfold Star at g; omega)).mpr
  intro k
  obtain ⟨x,hx,hit⟩ := all (k+1)
  refine ⟨place x k k,pos hx _ _,?_,clear_of_either g hit⟩
  unfold place
  rw [← Nat.mul_pow]
  exact Nat.dvd_mul_right _ _

/-- Choose a strip in any high-weight region large enough for the
requested square and observation length. -/
theorem find_frame (g : Star u v) (h : OffsetGrid.Unbounded u v) (k L R : Nat) :
    ∃ B m, R < B ∧ Frame B L m (6^k) ∧ Zone u v (6^k*B) (6^k*radius L m) := by
  let D := 6^k
  have pd : 0 < D := Nat.pow_pos (by decide)
  have cop : Nat.Coprime 5 D := (by decide : Nat.Coprime 5 6).pow_right k
  have good : ¬ 5 ∣ D := by
    intro hd
    have := cop.dvd_of_dvd_mul_left (show 5 ∣ D*1 by simpa using hd)
    omega
  let m := 2*(D*104+5*L)+30
  have sz : m < 3^m := Nat.lt_pow_self (by decide)
  let r := D*radius L m + D*(5*3^m+104) + D*R
  obtain ⟨x,high⟩ := h (3*r+13)
  have z := zone_of_weight (r := r) g (Nat.le_of_lt high)
  have left := z.left
  obtain ⟨B,f,lo,hi,eq⟩ := choose_base (L := L) (x-5*r) good pd sz
  have lt : D*R < D*B := by unfold r at *; omega
  refine ⟨B,m,(Nat.mul_lt_mul_left pd).mp lt,f,?_⟩
  change Zone u v (D*B) (D*radius L m)
  exact z.sub (by unfold r at *; omega) (by unfold r at *; omega) eq

private theorem descendants {R : Nat}
    (z : Zone u v (place B k k) (place R k k)) (hi : i ≤ k) (hj : j ≤ k) :
    Zone u v (place B i j) (place R i j) := by
  have strip (a b : Nat) (ha : i ≤ a) (hb : j ≤ b)
      (zone : Zone u v (place B a b) (place R a b)) :
      Zone u v (place B i j) (place R i j) := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    clear ha hb
    induction c with
    | zero =>
      induction d with
      | zero => exact zone
      | succ d ih =>
        rw [Nat.add_succ] at zone
        rw [up_three,up_three] at zone
        exact ih (zone.third rfl (Nat.le_refl _))
    | succ c ih =>
      rw [Nat.add_succ] at zone
      rw [up_two,up_two] at zone
      exact ih (zone.half rfl (Nat.le_refl _))
  exact strip k k hi hj z

private theorem fragment (g : Star u v) (f : Frame B (L+5) h D)
    (z : Zone u v (A*B) (A*radius (L+5) h)) (pa : 0 < A) (lim : A ≤ D) :
    Ordinary u v L (A*B) := by
  have hits (t : Nat) (hi : t ≤ L+4) (alt : t%5 = u ∨ t%5 = v) :
      value u v (A*B+t) = 0 := by
    obtain ⟨p,q⟩ := f.flanks g z pa lim (t := t/5+1) (by omega) (by omega)
    unfold Star at g
    rcases alt with e|e
    · rw [show A*B+t = A*B+5*(t/5+1)-v by omega]
      exact p
    · rw [show A*B+t = A*B+5*(t/5+1)-u by omega]
      exact q
  intro t ht
  refine ⟨?_,hits t (by omega)⟩
  intro hz
  have e₁ : ¬ ((t+u)%5 = u ∨ (t+u)%5 = v) := by
    intro h
    have e := hits (t+u) (by unfold Star at g; omega) h
    rw [← Nat.add_assoc] at e
    exact add_u_ne g.pos.1 hz e
  have e₂ : ¬ ((t+v)%5 = u ∨ (t+v)%5 = v) := by
    intro h
    have e := hits (t+v) (by unfold Star at g; omega) h
    rw [← Nat.add_assoc] at e
    exact add_v_ne (Nat.lt_trans g.pos.1 g.pos.2) hz e
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- One starting point works for the whole square, and can be put
beyond any prescribed cutoff. -/
theorem ordinary_square (g : Star u v) (h : OffsetGrid.Unbounded u v) (k L R : Nat) :
    ∃ x, R < x ∧ Everywhere (Ordinary u v L) x (k+1) := by
  obtain ⟨B,m,lb,f,z⟩ := find_frame g h k (L+5) R
  have top : Zone u v (place B k k) (place (radius (L+5) m) k k) := by
    unfold place
    rw [← Nat.mul_pow]
    exact z
  refine ⟨B,lb,?_⟩
  intro i j hi hj
  have lim : 2^i*3^j ≤ 6^k := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : i ≤ k)) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j ≤ k)))
    rw [← Nat.mul_pow]
    exact Nat.le_refl _
  exact fragment g f (descendants top (by omega : i ≤ k) (by omega : j ≤ k))
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) lim

theorem thick_hit (g : Star u v) (h : OffsetGrid.Unbounded u v) (ht : t = u ∨ t = v) :
    Thick (Hit u v t) := by
  intro k
  obtain ⟨x,hx,sq⟩ := ordinary_square g h k t 0
  have lt : t < 5 := by unfold Star at g; omega
  refine ⟨x,hx,?_⟩
  intro i j hi hj
  exact (sq i j (by omega) (by omega) t (Nat.le_refl _)).mpr (by rw [Nat.mod_eq_of_lt lt]; exact ht)

theorem either_iff (g : Star u v) : Thick (Either u v) ↔ OffsetGrid.Unbounded u v :=
  ⟨unbounded_of_either g,fun h =>
    (thick_hit g h (Or.inl rfl)).mono fun _ hz => Or.inl hz⟩

theorem hit_iff (g : Star u v) (ht : t = u ∨ t = v) :
    Thick (Hit u v t) ↔ OffsetGrid.Unbounded u v := by
  refine ⟨fun h => unbounded_of_either g (h.mono ?_),fun h => thick_hit g h ht⟩
  intro x hx
  rcases ht with rfl|rfl
  · exact Or.inl hx
  · exact Or.inr hx

theorem ordinary_iff (g : Star u v) :
    (∀ L, Thick (Ordinary u v L)) ↔ OffsetGrid.Unbounded u v := by
  constructor
  · intro h
    apply (hit_iff g (t := u) (.inl rfl)).mp
    apply (h u).mono
    intro x hx
    exact (hx u (Nat.le_refl _)).mpr
      (.inl (Nat.mod_eq_of_lt (by unfold Star at g; omega)))
  · intro h L k
    obtain ⟨x,hx,sq⟩ := ordinary_square g h k L 0
    exact ⟨x,hx,fun _ _ hi hj => sq _ _ (by omega) (by omega)⟩

end IMark.Long.GrowthSquare
