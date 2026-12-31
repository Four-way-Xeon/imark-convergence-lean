import IMark.Research.Density

/-!
# Amplifying short perfect windows at arbitrary rounded quotients

At every vertex of a triangular array of floor quotients we examine
twelve consecutive window counts. If all tests attain two, the top
row agrees with a single phase for at least 15 times 2^k steps.
There are no smooth-divisibility or lower-size hypotheses on the top.

To lift a zero at y past the initial strip, reduce y to a representative
in the strip modulo 10 for one division and modulo 15 for the other.
Each representative is positive, a zero, and divisible by the division
being tested. Its quotient and the target quotient are congruent modulo
five and lie in the same pure lower interval.
-/

namespace IMark.Long.SlidingGrid

open Density Tracks

variable {u v n x y r L i j k c : Nat}

/-- The twelve tested window starts are n through n+11. -/
def Full (u v n : Nat) : Prop :=
  ∀ t, t < 12 → window u v (n+t) = 2

/-- Both zeros and nonzeros are prescribed in the inclusive interval. -/
def Pure (u v n L r : Nat) : Prop :=
  ∀ x, n ≤ x → x ≤ n+L → (value u v x = 0 ↔ flank u x r)

theorem Pure.pattern (h : Pure u v n L r) : Pattern u v n (n+L) r :=
  fun x hl hr => (h x hl hr).mpr

theorem Pure.same (h : Pure u v n L r)
    (hx : n ≤ x) (hx' : x ≤ n+L) (hy : n ≤ y) (hy' : y ≤ n+L)
    (he : x%5 = y%5) : value u v x = 0 ↔ value u v y = 0 := by
  rw [h x hx hx', h y hy hy']
  unfold flank
  omega

private theorem occupied (h : Row u v) (hv : v ≤ x)
    (hz : value u v x = 0)
    (hu' : flank u (x-u) r → value u v (x-u) = 0)
    (hv' : flank u (x-v) r → value u v (x-v) = 0) : flank u x r := by
  have hu := sub_u_ne (by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
    (by unfold Row at h; omega) hz
  have ht := sub_v_ne (by unfold Row at h; omega) hv hz
  have h₁ := mt hu' hu
  have h₂ := mt hv' ht
  unfold flank at *
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- A short strip of full windows has exactly one pair of zero classes. -/
theorem seed (h : Row u v) (hf : Full u v n) : ∃ r, Pure u v n 15 r := by
  obtain ⟨r,hp⟩ := full_pattern h (a := n) (B := n+11) (by omega)
    (fun x hl hr => by simpa only [Nat.add_sub_of_le hl] using hf (x-n) (by omega))
  refine ⟨r, ?_⟩
  intro x hl hr
  refine ⟨?_, hp x hl (by omega)⟩
  intro hz
  have inner (y : Nat) (hy : n+4 ≤ y) (hy' : y ≤ n+15)
      (he : value u v y = 0) : flank u y r :=
    occupied h (by unfold Row at h; omega) he
      (hp _ (by unfold Row at h; omega) (by omega))
      (hp _ (by unfold Row at h; omega) (by omega))
  by_cases hx : n+4 ≤ x
  · exact inner x hx hr hz
  have h₁ : window u v x = 2 := by
    simpa only [Nat.add_sub_of_le hl] using hf (x-n) (by omega)
  have h₂ : window u v (x+1) = 2 := by
    simpa only [Nat.add_sub_of_le (show n ≤ x+1 by omega)] using hf (x+1-n) (by omega)
  unfold window count at h₁ h₂
  have hs := slide (mark u v) x 5
  have hm := mark_iff.mpr hz
  have ht := inner (x+5) (by omega) (by omega) (mark_iff.mp (by omega))
  unfold flank at *
  omega

private theorem avoid (hs : Pure u v n 15 r)
    (h₂ : ∃ t, Pure u v (n/2) L t) (h₃ : ∃ t, Pure u v (n/3) L t)
    (hl : n+15 < y) (hr : y ≤ n+2*L) (hy : flank u y r) :
    0 ∉ divValues u v y := by
  intro g
  rcases gate_cases g with ⟨hd,hz⟩ | ⟨hd,hz⟩
  · let z := n+1+(y-n-1)%10
    have he : 2*(z/2) = z := by unfold z; omega
    have hp := hs.pattern z (by unfold z; omega) (by unfold z; omega)
      (by unfold flank at *; unfold z; omega)
    have hq := quotient_ne (d := 2) (.inl rfl) (q := z/2) (by unfold z; omega)
      (u := u) (v := v) (by rwa [he])
    obtain ⟨_,ht⟩ := h₂
    apply hq
    apply (ht.same (y := y/2) (by omega) (by omega) (by omega) (by omega)
      (by unfold z; omega)).mpr
    exact hz
  · let z := n+1+(y-n-1)%15
    have he : 3*(z/3) = z := by unfold z; omega
    have hp := hs.pattern z (by unfold z; omega) (by unfold z; omega)
      (by unfold flank at *; unfold z; omega)
    have hq := quotient_ne (d := 3) (.inr rfl) (q := z/3) (by unfold z; omega)
      (u := u) (v := v) (by rwa [he])
    obtain ⟨_,ht⟩ := h₃
    apply hq
    apply (ht.same (y := y/3) (by omega) (by omega) (by omega) (by omega)
      (by unfold z; omega)).mpr
    exact hz

/-- The phases in the two lower strips need not be supplied explicitly. -/
theorem extend (h : Row u v) (hs : Pure u v n 15 r)
    (h₂ : ∃ t, Pure u v (n/2) L t) (h₃ : ∃ t, Pure u v (n/3) L t) :
    Pure u v n (2*L) r := by
  have hu : 0 < u := by unfold Row at h; omega
  have hv : u < v := by unfold Row at h; omega
  have hsum : u+v = 5 := by unfold Row at h; omega
  intro y hl hr
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y ≤ n+15
    · exact hs y hl hy
    constructor
    · intro hz
      exact occupied h (by omega) hz
        (ih (y-u) (by omega) (by omega) (by omega)).mpr
        (ih (y-v) (by omega) (by omega) (by omega)).mpr
    intro hf
    have ht := (ih (y-5) (by omega) (by omega) (by omega)).mpr
      (by unfold flank at *; omega)
    have he := (real_step hu hv ht).2.2
    rw [hsum, Nat.sub_add_cancel (by omega : 5 ≤ y)] at he
    exact he.mpr (avoid hs h₂ h₃ (by omega) hr hf)

def Box (u v n k : Nat) : Prop :=
  ∀ i j, i+j ≤ k → Full u v (n/2^i/3^j)

theorem Box.half (h : Box u v n (k+1)) : Box u v (n/2) k := by
  intro i j he
  simpa only [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (2^i) 2,
    Nat.mul_assoc] using h (i+1) j (by omega)

theorem Box.third (h : Box u v n (k+1)) : Box u v (n/3) k := by
  intro i j he
  simpa only [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 3 (2^i),
    Nat.mul_comm (3^j) 3,Nat.mul_assoc] using h i (j+1) (by omega)

theorem Box.top (h : Box u v n k) : Full u v n := by
  simpa using h 0 0 (by omega)

/-- Floor quotients commute, so there are only quadratically many strips. -/
theorem amplify (h : Row u v) (hb : Box u v n k) :
    ∃ r, Pure u v n (15*2^k) r := by
  induction k generalizing n with
  | zero => exact seed h hb.top
  | succ k ih =>
    obtain ⟨r,hs⟩ := seed h hb.top
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact ⟨r,extend h hs (ih hb.half) (ih hb.third)⟩

/-- A uniform bound must exceed a quantity exponential in the grid depth. -/
theorem lower (h : Row u v) (hb : Box u v n k) (hc : PaperBound u v c) :
    15*2^k < c + (if u = 1 then 44 else 35) := by
  obtain ⟨_,hp⟩ := amplify h hb
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have := bound14 hc hp.pattern
    change 15*2^k < c+44
    omega
  · have := bound23 hc hp.pattern
    change 15*2^k < c+35
    omega

/-- Every top, including an arbitrary nonmultiple of six, is covered. -/
theorem cover (h : Row u v) (hc : PaperBound u v c)
    (hk : c + (if u = 1 then 44 else 35) ≤ 15*2^k) (n : Nat) :
    ∃ i j, i+j ≤ k ∧ ∃ t, t < 12 ∧ window u v (n/2^i/3^j+t) < 2 := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_le hk
  apply lower (n := n) h _ hc
  intro i j hij t ht
  exact Nat.le_antisymm (window_info h _).1
    (Nat.le_of_not_gt fun e => no ⟨i,j,hij,t,ht,e⟩)

theorem no_uniform (h : Row u v) (hd : ∀ k, ∃ n, Box u v n k) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨n,hb⟩ := hd (c+44)
  have hl := lower h hb hc
  have := Nat.lt_pow_self (by decide : 1 < 2) (n := c+44)
  split at hl <;> omega

end IMark.Long.SlidingGrid
