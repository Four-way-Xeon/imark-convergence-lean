import IMark.Research.DyadicTransfer
import IMark.Research.RankWeightExact
import IMark.Research.Waves14
import IMark.Research.Waves23

/-!
# Empty finite binary subtrees

If the losing multiples of five have nowhere dense binary limit
positions, each interval contains an arbitrarily deep finite subtree
without exceptional zeros. Its depth is prescribed before the root
is chosen. The root can be chosen at every sufficiently late scale
of a smaller interval.

The exact projection cost gives a high-weight region simultaneously
on all the dyadic levels. The exceptional residues of Waves14 and
Waves23 then miss the chosen subtree modulo a large power of three.
-/

namespace IMark.Dyadic

open Long Long.OffsetGrid

variable {P : Nat → Prop} {u a b l h d k R T n : Nat}

/-- An arbitrary fixed dilation preserves nowhere density. -/
theorem ND.times (nd : ND P) (hd : 0 < d) : ND (Times P d) := by
  intro a b ha hab
  let s := 2*d+2
  let x := a*2^s/d+1
  have lo : a*2^s < d*x := by
    have := Nat.div_add_mod (a*2^s) d
    have := Nat.mod_lt (a*2^s) hd
    unfold x
    rw [Nat.mul_succ]
    omega
  have hi : d*(x+1) < b*2^s := by
    have e := Nat.mul_le_mul_right (2^s) hab
    rw [Nat.succ_mul] at e
    have := Nat.lt_pow_self (n := s) (a := 2) (by decide)
    have := Nat.div_add_mod (a*2^s) d
    unfold x
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  obtain ⟨r,l,h,hl,lh,hh,g⟩ := nd x (x+1) (Nat.succ_pos _) (by omega)
  refine ⟨s+r,d*l,d*h,?_,Nat.mul_lt_mul_of_pos_left lh hd,?_,g.times hd⟩
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right lo (Nat.pow_pos (by decide)))
      (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hl hd)
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hh hd)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by decide)))

private def Excludes (P : Nat → Prop) (a b K T : Nat) :=
  ∀ j, j ≤ K → ∀ t, T ≤ t → ∀ m, a*2^t ≤ 3^j*m → 3^j*m ≤ b*2^t → ¬ P m

private theorem ND.common (nd : ND P) (ha : 0 < a) (hab : a < b) (K : Nat) :
    ∃ r l h T, a*2^r < l ∧ l < h ∧ h < b*2^r ∧ Excludes P l h K T := by
  induction K with
  | zero =>
    obtain ⟨r,l,h,hl,lh,hh,T,g⟩ := nd a b ha hab
    refine ⟨r,l,h,T,hl,lh,hh,?_⟩
    intro j hj
    simpa [show j = 0 by omega] using g
  | succ K ih =>
    obtain ⟨r,l,h,T,hl,lh,hh,g⟩ := ih
    have next := nd.times (Nat.pow_pos (n := K+1) (by decide : 0 < 3))
    obtain ⟨s,x,y,hx,xy,hy,U,f⟩ := next l h (by omega) lh
    refine ⟨r+s,x,y,T+U,?_,xy,?_,?_⟩
    · rw [Nat.pow_add,← Nat.mul_assoc]
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by decide))) hx
    · rw [Nat.pow_add,← Nat.mul_assoc]
      exact Nat.lt_trans hy (Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos (by decide)))
    intro j hj t ht m lo hi
    by_cases e : j ≤ K
    · apply g j e (s+t) (by omega) m
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hx)) lo
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_of_lt hy))
    · rw [show j = K+1 by omega] at lo hi
      intro z
      exact f t (by omega) _ lo hi ⟨Nat.dvd_mul_right _ _,by
        rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 3))]
        exact z⟩

/-- A high-weight interval in every prescribed interval of binary
coordinates. The width and starting exponent may depend on R. -/
theorem ND.heavy (nd : ND (Center u)) (hu : u = 1 ∨ u = 2) (ha : 0 < a) (hab : a < b)
    (R : Nat) : ∃ r l h T, a*2^r < l ∧ l < h ∧ h < b*2^r ∧
      ∀ t, T ≤ t → ∀ n, l*2^t+5*R ≤ n → n ≤ h*2^t → 5 ∣ n → R ≤ weight u (5-u) n := by
  obtain ⟨r,l,h,T,hl,lh,hh,g⟩ := nd.common ha hab (2*R)
  refine ⟨r,l,h,T+2*R,hl,lh,hh,?_⟩
  intro t ht n lo hi hd
  have star : Rank.Star u (5-u) := by rcases hu with rfl|rfl <;> simp [Rank.Star]
  apply Classical.byContradiction
  intro low
  obtain ⟨i,j,m,s,hz,he,hc⟩ := minimum star (n := n) (Or.inl hd)
  have p : 0 < 2^i := Nat.pow_pos (by decide)
  have q : 0 < 3^j := Nat.pow_pos (by decide)
  have h₁ := Nat.le_mul_of_pos_left (3^j+1) p
  have h₂ := Nat.le_mul_of_pos_right (2^i) (show 0 < 3^j+1 by omega)
  have := Nat.lt_pow_self (n := i) (a := 2) (by decide)
  have := Nat.lt_pow_self (n := j) (a := 3) (by decide)
  have cop : Nat.Coprime 5 (2^i*3^j) :=
    ((show Nat.Coprime 5 2 by decide).pow_right i).mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right j)
  have hm : 5 ∣ m := by
    apply cop.dvd_of_dvd_mul_left
    rw [Nat.mul_assoc]
    exact (Nat.dvd_add_left (Nat.dvd_mul_left 5 s)).mp (by rwa [he])
  have pow : 2^(t-i)*2^i = 2^t := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  apply g j (by omega) (t-i) (by omega) m _ _ ⟨hm,hz⟩
  · apply Nat.le_of_mul_le_mul_right _ p
    rw [Nat.mul_assoc l,pow,Nat.mul_comm (3^j*m)]
    omega
  · apply Nat.le_of_mul_le_mul_right _ p
    rw [Nat.mul_assoc h,pow,Nat.mul_comm (3^j*m)]
    omega

/-- Both games admit the same coarse exclusion zone for exceptional
zeros, expressed at twice the heap index. -/
theorem near_power (hu : u = 1 ∨ u = 2) (k : Nat)
    (big : 5*(4200*3^k)+5 < n)
    (high : ∀ y, n ≤ y+5*(4200*3^k)+5 → y ≤ n+5*(4200*3^k)+5 →
      5 ∣ y → 4200*3^k ≤ weight u (5-u) y) (e : Extra u n) :
    ∃ z, 3^k ∣ z ∧ z ≤ 2*n+30 ∧ 2*n ≤ z+30 := by
  let x := 5*((n+2)/5)
  have hx : 5 ∣ x := Nat.dvd_mul_right _ _
  have left : x ≤ n+2 := by unfold x; omega
  have right : n ≤ x+2 := by unfold x; omega
  have pos : 0 < 3^k := Nat.pow_pos (by decide)
  obtain ⟨hit,h₁,h₂⟩ := e
  have ne : n ≠ x := by
    intro eq
    exact weight_pos.mp (Nat.lt_of_lt_of_le (by omega) (high n (by omega) (by omega)
      (by omega))) hit
  rcases hu with rfl|rfl
  · have zone : Waves14.Zone x (4200*3^k) := by
      refine ⟨by omega,?_⟩
      intro y lo hi hr
      exact high y (by omega) (by omega) (by omega)
    rcases (show n = x-2 ∨ n = x+2 by omega) with hn|hn
    · have h : Waves14.L x := by unfold Waves14.L; rw [← hn]; exact hit
      have d := Waves14.left_residue (k := k) (zone.trim (by omega)) h
      exact ⟨_,Nat.dvd_mul_left_of_dvd d 2,by omega,by omega⟩
    · have h : Waves14.R x := by unfold Waves14.R; rw [← hn]; exact hit
      exact ⟨_,Waves14.right_residue (k := k) (zone.trim (by omega)) h,by omega,by omega⟩
  · have zone : Waves23.Zone x (4200*3^k) := by
      refine ⟨by omega,?_⟩
      intro y lo hi hr
      exact high y (by omega) (by omega) (by omega)
    rcases (show n = x-1 ∨ n = x+1 by omega) with hn|hn
    · have h : Waves23.L x := by unfold Waves23.L Grid.leftBit; rw [← hn]; exact hit
      rcases Waves23.left_residues (k := k) (zone.trim (by omega)) h with d|d <;>
        exact ⟨_,Nat.dvd_mul_left_of_dvd d 2,by omega,by omega⟩
    · have h : Waves23.R x := by unfold Waves23.R; rw [← hn]; exact hit
      rcases Waves23.right_residues (k := k) zone h with d|d <;>
        exact ⟨_,Nat.dvd_mul_left_of_dvd d 2,by omega,by omega⟩

/-- No hit in the first J generations below a single binary prefix.
The root itself is included as generation zero. -/
def Dry (P : Nat → Prop) (x J : Nat) :=
  ∀ j, j ≤ J → ∀ n, x*2^j ≤ n → n < (x+1)*2^j → ¬ P n

private theorem dry_of_heavy (hu : u = 1 ∨ u = 2) (k J : Nat)
    (size : 100*2^J+40 < 3^k) (wide : l < h)
    (heavy : ∀ t, T ≤ t → ∀ y, l*2^t+5*(4200*3^k) ≤ y → y ≤ h*2^t →
      5 ∣ y → 4200*3^k ≤ weight u (5-u) y)
    (t : Nat) (ht : T ≤ t) (large : 100001*3^k+200 ≤ 2^t) :
    ∃ x, l*2^t ≤ x ∧ x < h*2^t ∧ Dry (Extra u) x J := by
  let M := 3^k
  let z := l*2^t+50000*M
  let w := z/M+1
  let x := M*w+40
  have pos : 0 < M := Nat.pow_pos (by decide)
  have between : z < M*w ∧ M*w ≤ z+M := by
    have hd := Nat.div_add_mod z M
    have hm := Nat.mod_lt z pos
    unfold w
    rw [Nat.mul_succ]
    omega
  have width := Nat.mul_le_mul_right (2^t) wide
  rw [Nat.succ_mul] at width
  have edges : l*2^t+50000*M+40 ≤ x ∧ x+50000*M+40 ≤ h*2^t := by
    unfold x
    unfold z at between
    change 100001*M+200 ≤ 2^t at large
    omega
  refine ⟨x,by omega,by omega,?_⟩
  intro j hj n lo hi hit
  have pd : 0 < 2^j := Nat.pow_pos (by decide)
  have lo' := Nat.mul_le_mul_right (2^j) edges.1
  have hi' := Nat.mul_le_mul_right (2^j) edges.2
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc l,← Nat.pow_add] at lo'
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc h,← Nat.pow_add] at hi'
  rw [Nat.succ_mul] at hi
  have margin := Nat.le_mul_of_pos_right (50000*M) pd
  have margin' := Nat.le_mul_of_pos_right 40 pd
  have bot : l*2^(t+j)+50000*3^k+40 ≤ n := by change l*2^(t+j)+50000*M+40 ≤ n; omega
  have top : n+50000*3^k+20 ≤ h*2^(t+j) := by
    have e : 40*2^j = 39*2^j+2^j := Nat.succ_mul _ _
    have := Nat.le_mul_of_pos_right 39 pd
    change n+50000*M+20 ≤ h*2^(t+j)
    omega
  obtain ⟨r,div,left,right⟩ := near_power hu k (by omega : 5*(4200*3^k)+5 < n)
    (fun y ya yb hd => heavy (t+j) (by omega) y (by omega) (by omega) hd) hit
  obtain ⟨s,eq⟩ := div
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  let c := 2*w*2^j
  have dx : 2*(x*2^j) = M*c+80*2^j := by
    unfold x c
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm 2,Nat.mul_assoc M,
      show 80*2^j = 2*(40*2^j) by rw [← Nat.mul_assoc]]
    ac_rfl
  have lower : M*c < r := by omega
  have upper : r < M*(c+1) := by
    rw [Nat.mul_succ]
    change 100*2^J+40 < M at size
    omega
  change r = M*s at eq
  rw [eq] at lower upper
  have := (Nat.mul_lt_mul_left pos).mp lower
  have := (Nat.mul_lt_mul_left pos).mp upper
  omega

/-- At every sufficiently late binary scale in any positive interval
there is a complete finite tree without exceptional zeros. -/
theorem ND.dry (nd : ND (Center u)) (hu : u = 1 ∨ u = 2) (ha : 0 < a)
    (hab : a < b) (J : Nat) : ∃ N, ∀ t, N ≤ t →
      ∃ x, a*2^t ≤ x ∧ x < b*2^t ∧ Dry (Extra u) x J := by
  let k := 100*2^J+40
  obtain ⟨r,l,h,T,hl,lh,hh,heavy⟩ := nd.heavy hu ha hab (4200*3^k)
  refine ⟨r+T+100001*3^k+200,?_⟩
  intro t ht
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ t by omega)
  have big := Nat.lt_pow_self (n := s) (a := 2) (by decide)
  have size : 100*2^J+40 < 3^k := Nat.lt_pow_self (by decide)
  obtain ⟨x,lo,hi,dry⟩ := dry_of_heavy hu k J size lh heavy s (by omega) (by omega)
  rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact ⟨x,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hl)) lo,
    Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt hh)),dry⟩

end IMark.Dyadic
