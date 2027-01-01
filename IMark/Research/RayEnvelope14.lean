import IMark.Research.RayDrift14
import IMark.Research.OutcomeTransport
import IMark.Research.RankWeightExact

/-!
# Recovering a half window from separated multiples

The spacing is 45 * 3^34. It is large enough that even the largest
quotient scale used by FirstWindow14 cannot confuse two multiples.
At each stage the anchors of all late losing centres must acquire an
additional factor of two.
-/

namespace IMark.Long.FirstEvent14.Drift

open OffsetGrid OutcomeLoss

variable {N R r a b x y k n : Nat}

abbrev gap : Nat := 750473176484995605
abbrev radius : Nat := 4500000000000

theorem gap_eq : gap = 45*3^34 := by decide

def Close (x a : Nat) := x ≤ a+radius ∧ a ≤ x+radius

/-- Every late exceptional zero lies close to a widely spaced anchor,
and no such anchor has eight factors of two. -/
def Tube (N : Nat) :=
  ∀ x, N ≤ x → extra 1 4 x → ∃ a, gap ∣ a ∧ Close x a ∧ ¬ 2^8 ∣ a

/-- For central zeros only, require at least r factors of two in the
nearby anchor. The assertion at r = 8 will contradict Tube. -/
def Clean (R r : Nat) :=
  ∀ x a, R ≤ x → 5 ∣ x → Z x → gap ∣ a → Close x a → 2^r ∣ a

private theorem spacing (ha : gap ∣ a) (hb : gap ∣ b)
    (l : a ≤ b+700000000000000000) (u : b ≤ a+700000000000000000) : a = b := by
  have t : gap = 750473176484995605 := rfl
  by_cases p : a < b
  · have := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub hb ha)
    omega
  by_cases q : b < a
  · have := Nat.le_of_dvd (by omega : 0 < a-b) (Nat.dvd_sub ha hb)
    omega
  omega

private theorem project (s : Tube N) (h : Clean R r) (base : N ≤ R)
    (ha : gap ∣ a) (bad : ¬ 2^(r+1) ∣ a)
    (room : 144020*R+1000000000000000 ≤ a)
    (hy : 5 ∣ y) (l : 2*y ≤ a+25000000000000) (u : a ≤ 2*y+25000000000000) :
    36003 ≤ weight 1 4 y := by
  by_cases ok : 36003 ≤ weight 1 4 y
  · exact ok
  obtain ⟨i,j,m,t,z,e,c⟩ := minimum (Or.inl ⟨rfl,rfl⟩ : Rank.Star 1 4)
    (n := y) (Or.inl hy)
  let d := 2*(2^i*3^j)
  have e' : d*m + 10*t = 2*y := by
    unfold d
    rw [← e,Nat.mul_add]
    congr 1 <;> ac_rfl
  have h₅ : 5 ∣ m := by
    have cp : Nat.Coprime 5 (2^i*3^j) :=
      (Nat.Coprime.pow_right i (by decide : Nat.Coprime 5 2)).mul_right
        (Nat.Coprime.pow_right j (by decide : Nat.Coprime 5 3))
    apply cp.dvd_of_dvd_mul_left
    rw [Nat.mul_assoc]
    omega
  have cap : d ≤ 144012 := by
    unfold d
    rw [Nat.mul_add] at c
    omega
  have cost : t ≤ 36003 := by omega
  have hm : R ≤ m := by
    have := Nat.mul_le_mul_right m cap
    omega
  have hit : extra 1 4 m := ⟨by unfold Matching.Ideal; omega,z⟩
  obtain ⟨b,hb,⟨ml,mu⟩,_⟩ := s m (by omega) hit
  have f := Nat.mul_le_mul_left d ml
  have g := Nat.mul_le_mul_left d mu
  rw [Nat.mul_add] at f g
  have f' := Nat.mul_le_mul_right radius cap
  have aligned : a=d*b := by
    apply spacing ha (Nat.dvd_mul_left_of_dvd hb _)
    all_goals unfold radius at *; omega
  apply False.elim
  apply bad
  rw [aligned,Nat.pow_succ']
  exact Nat.mul_dvd_mul (show 2 ∣ d from Nat.dvd_mul_right _ _) (h m b hm h₅ z hb ⟨ml,mu⟩)

private theorem clean_window (s : Tube N) (h : Clean R r) (base : N ≤ R)
    (ha : gap ∣ a) (bad : ¬ 2^(r+1) ∣ a)
    (room : 144020*R+1000000000000000 ≤ a)
    (l : 5*k ≤ a+23000000000000) (u : a ≤ 5*k+23000000000000) : Window k := by
  apply of_zone
  refine ⟨by omega,?_⟩
  intro y yl yu yd
  exact project s h base ha bad room (by omega) (by omega) (by omega)


private theorem odd_mark (hn : 10 ≤ n) (z : Z (5*n-2)) : extra 1 4 (5*n-2) :=
  ⟨by unfold Matching.Ideal; omega,z⟩

/-- A displaced odd mark remains in the same family of anchor windows.
Reapplication of the tube after *each* tripling keeps the error bounded. -/
private theorem follow (s : Tube N) (h : Clean R r) (base : N ≤ R)
    (ha : gap ∣ a) (bad : ¬ 2^(r+1) ∣ a)
    (room : 144020*R+1000000000000000 ≤ a)
    (odd : ¬ 2 ∣ n) (z : Z (5*n-2))
    (l : 5*n ≤ a+4500000000015) (u : a ≤ 5*n+4500000000015) (j : Nat) :
    Z (5*(3^j*n)-2) ∧ 5*(3^j*n) ≤ 3^j*a+4500000000015 ∧
      3^j*a ≤ 5*(3^j*n)+4500000000015 := by
  induction j with
  | zero => simpa using And.intro z (And.intro l u)
  | succ j ih =>
    obtain ⟨v,p,q⟩ := ih
    let y := 3^j*n
    let c := 3^j*a
    have m : a ≤ c := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have lo : 5*y ≤ c+4500000000015 := p
    have hi : c ≤ 5*y+4500000000015 := q
    have odd' : ¬ 2 ∣ y :=
      fun t => odd ((Nat.Coprime.pow_right j (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left t)
    have hc : gap ∣ 3*c := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd ha _) _
    have f : ¬ 2^(r+1) ∣ 3*c := by
      intro d
      have cp := Nat.Coprime.pow_left (r+1) (by decide : Nat.Coprime 2 3)
      exact bad ((cp.pow_right j).dvd_of_dvd_mul_left (cp.dvd_of_dvd_mul_left d))
    have win := clean_window (k := 3*y) s h base hc f (by omega) (by omega) (by omega)
    have t := triple (n := y) (by omega) odd' v win
    obtain ⟨b,hb,⟨a₁,a₂⟩,_⟩ := s _ (by omega) (odd_mark (by omega) t)
    unfold radius at a₁ a₂
    have eq : b = 3*c := spacing hb hc (by omega) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 3 (3^j) a]
    change Z (5*(3*y)-2) ∧ 5*(3*y) ≤ 3*c+4500000000015 ∧
      3*c ≤ 5*(3*y)+4500000000015
    exact ⟨t,by omega,by omega⟩

/-- The half-scale mark puts the anchor on the even sublattice. The
other mark is odd and therefore cannot be exactly at that anchor.
After 27 triplings even an initial displacement of one exceeds the
permitted radius. -/
private theorem blocked (s : Tube N) (h : Clean R r) (base : N ≤ R)
    (ha : gap ∣ a) (bad : ¬ 2^(r+1) ∣ a)
    (room : 144020*R+1000000000000000 ≤ a)
    (near : Close (5*k) a) (z : Z (5*k))
    (hp : ∀ j, 1 ≤ j → j ≤ 4 → ¬ Z (5*(k-j))) : False := by
  unfold Close radius at near
  have win := clean_window (k := k) s h base ha bad room (by omega) (by omega)
  obtain ⟨d,_,q,e⟩ := pair (by omega) win hp z
  obtain ⟨b,hb,⟨a₁,a₂⟩,_⟩ := s _ (by omega) (odd_mark (by omega) q)
  unfold radius at a₁ a₂
  have eq : a=2*b := spacing ha (Nat.dvd_mul_left_of_dvd hb 2) (by omega) (by omega)
  obtain ⟨_,lo,hi⟩ := follow s h base ha bad room (by omega) e (by omega) (by omega) 27
  rw [show (3:Nat)^27=7625597484987 by decide] at lo hi
  omega

private theorem remove (s : Tube N) (h : Clean R r) (base : N ≤ R)
    (ha : gap ∣ a) (bad : ¬ 2^(r+1) ∣ a)
    (room : 144020*R+1000000000000000 ≤ a)
    (x : Nat) (hd : 5 ∣ x) (near : Close x a) : ¬ Z x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro z
    obtain ⟨k,rfl⟩ := hd
    apply blocked s h base ha bad room near z
    intro j hj h4 v
    unfold Close radius at near
    have e : extra 1 4 (5*(k-j)) := ⟨by unfold Matching.Ideal; omega,v⟩
    obtain ⟨b,hb,nb,_⟩ := s _ (by omega) e
    have n := nb
    unfold Close radius at n
    have eq := spacing hb ha (by omega) (by omega)
    exact ih (5*(k-j)) (by omega) (Nat.dvd_mul_right _ _) (eq ▸ nb) v

def cut (N r : Nat) := 150000^r * (N+gap)

private theorem cut_le (N r : Nat) : N+gap ≤ cut N r :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem Tube.clean (s : Tube N) (r : Nat) : Clean (cut N r) r := by
  induction r with
  | zero =>
    intro x a _ _ _ _ _
    simp
  | succ r ih =>
    intro x a hx d z ha near
    have step : cut N (r+1) = 150000*cut N r := by
      rw [cut,cut,Nat.pow_succ',Nat.mul_assoc]
    have cap := cut_le N r
    have base : N ≤ cut N r := by omega
    have l := near
    unfold Close radius at l
    have room : 144020*cut N r+1000000000000000 ≤ a := by unfold gap at cap; omega
    exact Classical.byContradiction fun bad => remove s ih base ha bad room x d near z

/-- A geometric condition on all exceptional zeros, with no reference
to any convergence assumption, excludes all sufficiently late central zeros. -/
theorem Tube.limit (s : Tube N) (hx : cut N 8 ≤ x) (hd : 5 ∣ x) : ¬ Z x := by
  intro z
  have := cut_le N 8
  obtain ⟨a,ha,near,bad⟩ := s x (by omega)
    ⟨by unfold Matching.Ideal; omega,z⟩
  exact bad (s.clean 8 x _ hx hd z ha near)

end IMark.Long.FirstEvent14.Drift
