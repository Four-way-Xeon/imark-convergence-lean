import IMark.Research.SevenGridRead

/-!
# Simultaneous unbounded weights at a common heap

The condition that the two weights can be large at the same heap is
equivalent to squares of arbitrary size on which a single observation at
y+7 gives a win in game one and a loss in game two. The same proof
works with any restriction on the residue of the heap modulo five.
-/

namespace IMark.Long.SevenGrid

open GrowthSquare GrowthWeight

variable {x i j u v k L m B R : Nat} {allowed : Nat → Prop}

def Together (y : Nat) : Prop := value 1 4 (y+7) ≠ 0 ∧ value 2 3 (y+7)=0

def JointWeight (allowed : Nat → Prop) :=
  ∀ K, ∃ n, allowed (n%5) ∧ K < OffsetGrid.weight 1 4 n ∧ K < OffsetGrid.weight 2 3 n

private theorem six (k : Nat) : 6^k%5=1 := by
  induction k with
  | zero => decide
  | succ j h => rw [Nat.pow_succ,Nat.mul_mod,h]

private theorem lower (z : Zone u v (place B k k) (place R k k)) (hi : i ≤ k) (hj : j ≤ k) :
    Zone u v (place B i j) (place R i j) := by
  have strip (a b : Nat) (ha : i ≤ a) (hb : j ≤ b)
      (h : Zone u v (place B a b) (place R a b)) :
      Zone u v (place B i j) (place R i j) := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    clear ha hb
    induction c with
    | zero =>
      induction d with
      | zero => exact h
      | succ d ih =>
        rw [Nat.add_succ,up_three,up_three] at h
        exact ih (h.third rfl (Nat.le_refl _))
    | succ c ih =>
      rw [Nat.add_succ,up_two,up_two] at h
      exact ih (h.half rfl (Nat.le_refl _))
  exact strip k k hi hj z

/-- The same frame is selected from two overlapping high-weight
intervals. Its centre and radius depend on no game-specific choices. -/
private theorem frame (h : JointWeight allowed) (k L R : Nat) :
    ∃ B m, R < B ∧ allowed (B%5) ∧ Frame B L m (6^k) ∧
      Zone 1 4 (place B k k) (place (radius L m) k k) ∧
      Zone 2 3 (place B k k) (place (radius L m) k k) := by
  let D := 6^k
  have pd : 0 < D := Nat.pow_pos (by decide)
  have md : D%5 = 1 := six k
  let m := 2*(D*104+5*L)+30
  let q := D*radius L m + D*(5*3^m+104) + D*R
  obtain ⟨x,res,z1,z2⟩ := h (3*q+13)
  have a := zone_of_weight (.inl ⟨rfl,rfl⟩ : Rank.Star 1 4) (r := q) (Nat.le_of_lt z1)
  have b := zone_of_weight (.inr ⟨rfl,rfl⟩ : Rank.Star 2 3) (r := q) (Nat.le_of_lt z2)
  have left := a.left
  obtain ⟨B,f,lo,hi,eq⟩ := choose_base (L := L) (x-5*q) (by omega : ¬ 5 ∣ D) pd
    (Nat.lt_pow_self (n := m) (by decide : 1 < 3))
  have lt : D*R < D*B := by unfold q at *; omega
  have sub {u v : Nat} (t : Zone u v (x-5*q) q) :
      Zone u v (place B k k) (place (radius L m) k k) := by
    unfold place
    rw [← Nat.mul_pow]
    change Zone u v (D*B) (D*radius L m)
    exact t.sub (by unfold q at *; omega) (by unfold q at *; omega) eq
  refine ⟨B,m,(Nat.mul_lt_mul_left pd).mp lt,?_,f,sub a,sub b⟩
  rw [Nat.mul_mod,md,Nat.one_mul,Nat.mod_mod] at eq
  rwa [show B%5=x%5 by omega]

private theorem word (g : Rank.Star u v)
    (f : Frame B (L+5) m (6^k))
    (z : Zone u v (place B k k) (place (radius (L+5) m) k k))
    (l : i ≤ k) (r : j ≤ k) : Ordinary u v L (place B i j) := by
  have lim : 2^i*3^j ≤ 6^k := by
    rw [show 6^k = 2^k*3^k by rw [← Nat.mul_pow]]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
      (Nat.pow_le_pow_right (by decide) r)
  have sub := lower z l r
  have hits (t : Nat) (ht : t ≤ L+4) (e : t%5 = u ∨ t%5 = v) :
      value u v (place B i j+t)=0 := by
    obtain ⟨p,q⟩ := f.flanks g sub (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      lim (t := t/5+1) (by omega) (by omega)
    unfold place
    unfold Rank.Star at g
    rcases e with e|e
    · rw [show 2^i*3^j*B+t = 2^i*3^j*B+5*(t/5+1)-v by omega]
      exact p
    rw [show 2^i*3^j*B+t = 2^i*3^j*B+5*(t/5+1)-u by omega]
    exact q
  intro t ht
  refine ⟨?_,hits _ (by omega)⟩
  intro hz
  by_cases one : (t+u)%5 = u ∨ (t+u)%5 = v
  · have bad := hits _ (by unfold Rank.Star at g; omega) one
    rw [← Nat.add_assoc] at bad
    exact False.elim (Tracks.add_u_ne g.pos.1 hz bad)
  by_cases two : (t+v)%5 = u ∨ (t+v)%5 = v
  · have bad := hits _ (by unfold Rank.Star at g; omega) two
    rw [← Nat.add_assoc] at bad
    exact False.elim (Tracks.add_v_ne (by have := g.pos; omega) hz bad)
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- Both ordinary words can be placed at every vertex, at the same
time, with an arbitrary lower bound on the base of the square. -/
theorem JointWeight.words (h : JointWeight allowed) (k L R : Nat) :
    ∃ B, R < B ∧ allowed (B%5) ∧
      Everywhere (fun y => Ordinary 1 4 L y ∧ Ordinary 2 3 L y) B (k+1) := by
  obtain ⟨B,m,lb,res,f,z1,z2⟩ := frame h k (L+5) R
  refine ⟨B,lb,res,?_⟩
  intro i j l r
  exact ⟨word (.inl ⟨rfl,rfl⟩) f z1 (by omega) (by omega),
         word (.inr ⟨rfl,rfl⟩) f z2 (by omega) (by omega)⟩

theorem both (h : Everywhere Together x k) :
    Everywhere (Reads 1 4) x k ∧ Everywhere (Reads 2 3) x k := by
  exact ⟨fun _ _ i j => iff_of_false (h _ _ i j).1 (by decide),
         fun _ _ i j => iff_of_true (h _ _ i j).2 rfl⟩

theorem joint_iff (allowed : Nat → Prop) :
    JointWeight allowed ↔ ∀ k, ∃ x, 0 < x ∧ allowed (x%5) ∧ Everywhere Together x k := by
  constructor
  · intro h k
    obtain ⟨B,x,r,s⟩ := h.words k 7 0
    refine ⟨B,x,r,?_⟩
    intro i j l m
    obtain ⟨a,b⟩ := s i j (by omega) (by omega)
    exact ⟨fun z => (by decide : ¬(7%5=1 ∨ 7%5=4)) ((a 7 (by decide)).mp z),
      (b 7 (by decide)).mpr (by decide)⟩
  · intro p k
    obtain ⟨x,hx,r,h⟩ := p (k+5)
    obtain ⟨a,b⟩ := both h
    exact ⟨top x k,by rwa [top_mod],
      Nat.lt_of_le_of_lt (depth k) (high (.inl ⟨rfl,rfl⟩) hx a),
      Nat.lt_of_le_of_lt (depth k) (high (.inr ⟨rfl,rfl⟩) hx b)⟩

end IMark.Long.SevenGrid
