import IMark.Research.CascadeDefs

/-!
# Paying for descent by locally separated centres

Choose the last tested radius without a backward step. Its extra
sample pays for the next increment in the exponent. Each step
therefore buys a comparable number of separated centres. Distinct
batches have strictly increasing exponents of two in their scales.
-/

namespace IMark.Long.Cascade

variable {P : Nat → Prop} {n B D C k q : Nat}

theorem Near.widen {x y r s : Nat} (h : Near x y r) (le : r ≤ s) : Near x y s :=
  ⟨Nat.le_trans h.1 (Nat.add_le_add_left le _),Nat.le_trans h.2 (Nat.add_le_add_left le _)⟩

theorem Near.symm {x y r : Nat} (h : Near x y r) : Near y x r := ⟨h.2,h.1⟩

theorem Near.mul {x y r : Nat} (h : Near x y r) (d : Nat) :
    Near (d*x) (d*y) (d*r) := by
  have l := Nat.mul_le_mul_left d h.1
  have u := Nat.mul_le_mul_left d h.2
  rw [Nat.mul_add] at l u
  exact ⟨l,u⟩

theorem Near.trans {x y z r s : Nat} (h : Near x y r) (h' : Near y z s) :
    Near x z (r+s) := by
  unfold Near at *
  omega

theorem Back.widen (h : Back P n B) (le : B ≤ D) : Back P n D := by
  obtain ⟨i,j,y,pos,sz,p,e⟩ := h
  exact ⟨i,j,y,pos,Nat.le_trans sz le,p,e.widen le⟩

theorem Crowd.widen (h : Crowd P n k B) (le : B ≤ D) : Crowd P n k D := by
  obtain ⟨a,t,u,l,f,good,space⟩ := h
  exact ⟨a,t,u,Nat.le_trans l le,f,fun i hi =>
    ⟨(good i hi).1,(good i hi).2.widen le⟩,space⟩

private theorem solo (h : P n) (one : 1 ≤ B) : Crowd P n 1 B := by
  refine ⟨1,0,.inl rfl,one,fun _ => n,fun _ _ => ⟨h,?_⟩,?_⟩
  · simp [Near]
  intro i j hi hj
  omega

/-- A step at radius 3^(C*k) either descends or pays for k+1
samples. The extra sample removes a factor of two in the exponent. -/
def Supply (P : Nat → Prop) (C : Nat) : Prop :=
  ∀ n k : Nat, 1 ≤ k → 3^(C*k) ≤ n → P n →
    Back P n (3^(C*k)) ∨ Crowd P n (k+1) (3^(C*k))

def radius (C k : Nat) := 3^(C*k)
def rate (C : Nat) := 3^(C+1)

private theorem step_of_branch (h : Supply P C) (p : P n)
    (hk : 1 ≤ k) (big : 3^(C*k) ≤ n) :
    ∃ q, 1 ≤ q ∧ q ≤ k ∧ Crowd P n q (radius C q) ∧
      (q = k ∨ Back P n (radius C q)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      exact ⟨1,by decide,by decide,solo p (Nat.pow_pos (by decide)),.inl rfl⟩
    have lower : 3^(C*k) ≤ 3^(C*(k+1)) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left C (Nat.le_succ k))
    have prior := Nat.le_trans lower big
    rcases h n k (by omega) prior p with step|lots
    · obtain ⟨q,l,u,good,next⟩ := ih (by omega) prior
      refine ⟨q,l,by omega,good,.inr ?_⟩
      rcases next with e|ok
      · subst q
        exact step
      exact ok
    exact ⟨k+1,hk,Nat.le_refl _,lots.widen lower,.inl rfl⟩

theorem rate_pos (C : Nat) : 0 < rate C := Nat.pow_pos (by decide)

private theorem allowance (h : 1 ≤ q) :
    3*radius C q ≤ rate C ^ q := by
  unfold radius rate
  rw [← Nat.pow_mul,← Nat.pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem spare (h : 1 ≤ q) (le : q ≤ k) :
    3*(radius C q * rate C ^ (k-q)) ≤ rate C ^ k := by
  rw [← Nat.mul_assoc]
  have := Nat.mul_le_mul_right (rate C ^ (k-q)) (allowance (C := C) h)
  rwa [← Nat.pow_add, Nat.add_sub_of_le le] at this

private theorem spare' (h : 1 ≤ q) (le : q ≤ k) :
    radius C q ≤ rate C ^ k := by
  have := spare (C := C) h le
  have small := Nat.le_mul_of_pos_right (radius C q)
    (Nat.pow_pos (n := k-q) (rate_pos C))
  omega

structure Seed where
  a : Nat
  i : Nat
  j : Nat
  x : Nat

namespace Seed

def d (s : Seed) := 2^s.i*3^s.j

def Good (s : Seed) (P : Nat → Prop) (n B : Nat) :=
  (s.a = 1 ∨ s.a = 2) ∧ s.d ≤ B ∧ P s.x ∧ Near (s.d*s.x) (s.a*n) B

def Apart (s t : Seed) :=
  s.i < t.i ∨ (s.d = t.d ∧ s.a = t.a ∧ s.x+100000000000000 ≤ t.x)

def lift (i j : Nat) (s : Seed) : Seed := ⟨s.a,i+s.i,j+s.j,s.x⟩

theorem pos (s : Seed) : 0 < s.d :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem lifted (i j : Nat) (s : Seed) : (lift i j s).d = 2^i*3^j*s.d := by
  simp only [d,lift,Nat.pow_add]
  ac_rfl

theorem Apart.lifted {s t : Seed} (h : s.Apart t) (i j : Nat) :
    (lift i j s).Apart (lift i j t) := by
  rcases h with h|⟨e,k⟩
  · exact .inl (Nat.add_lt_add_left h i)
  exact .inr ⟨by rw [Seed.lifted,Seed.lifted,e],k⟩

end Seed

def Collected (P : Nat → Prop) (n B k : Nat) : Prop :=
  ∃ f : Nat → Seed, (∀ i, i < k → (f i).Good P n B) ∧
    ∀ i j, i < j → j < k → (f i).Apart (f j)

private theorem Batch {B : Nat} (c : Crowd P n q B) :
    ∃ f : Nat → Seed, (∀ i, i < q → (f i).Good P n B ∧ (f i).i = 0) ∧
      ∀ i j, i < j → j < q → (f i).Apart (f j) := by
  obtain ⟨a,h,ha,hb,f,e,space⟩ := c
  refine ⟨fun i => ⟨a,0,h,f i⟩,?_,?_⟩
  · intro i hi
    refine ⟨⟨ha,?_,(e i hi).1,?_⟩,rfl⟩
    · simpa [Seed.d] using hb
    simpa [Seed.d] using (e i hi).2
  intro i j ij hj
  exact .inr ⟨rfl,rfl,space _ _ ij hj⟩

private theorem tail {i j y : Nat} (hq : 1 ≤ q) (le : q ≤ k)
    (small : 2^i*3^j ≤ radius C q)
    (dx : Near (2^i*3^j*y) n (radius C q)) (large : rate C ^ k ≤ n) :
    rate C ^ (k-q) ≤ y ∧ ∀ s : Seed, s.Good P y (rate C^(k-q)) →
      (Seed.lift i j s).Good P n (rate C^k) := by
  let A := rate C ^ (k-q)
  let R := radius C q
  let d := 2^i*3^j
  have pos : 0 < A := Nat.pow_pos (rate_pos C)
  have board : 3*(R*A) ≤ rate C ^ k := spare hq le
  have reserve : R ≤ R*A := Nat.le_mul_of_pos_right _ pos
  have bound : d*A ≤ R*A := Nat.mul_le_mul_right _ small
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have hlt : d*y < d*A := Nat.mul_lt_mul_of_pos_left lt
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have hn : n ≤ d*y+R := dx.2
    omega
  intro s hs
  rcases hs with ⟨ha,hs,hp,he⟩
  refine ⟨ha,?_,hp,?_⟩
  · rw [Seed.lifted]
    have t : d*s.d ≤ d*A := Nat.mul_le_mul_left d hs
    change d*s.d ≤ _
    omega
  rw [Seed.lifted,Nat.mul_assoc]
  change Near (d*(s.d*s.x)) (s.a*n) (rate C ^ k)
  have ne : Near (d*(s.d*s.x)) (s.a*(d*y)) (d*A) := by
    rw [Nat.mul_left_comm s.a d]
    exact he.mul _
  refine (ne.trans (dx.mul s.a)).widen ?_
  change d*A+s.a*R ≤ _
  have two := Nat.mul_le_mul_right R (show s.a ≤ 2 by omega)
  omega

/-- A chain of variable-length steps supplies k samples. Each scale
factor and each accumulated error is at most rate(C)^k. -/
theorem collect (h : Supply P C) (hk : 1 ≤ k) (big : rate C ^ k ≤ n) (p : P n) :
    Collected P n (rate C ^ k) k := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    have base : 3^(C*k) ≤ rate C ^ k := by
      unfold rate
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨q,hq,le,crowd,after⟩ := step_of_branch h p hk (Nat.le_trans base big)
    obtain ⟨f,hf,sep⟩ := Batch (crowd.widen (spare' hq le))
    by_cases endpt : q = k
    · subst q
      exact ⟨f,fun i hi => (hf _ hi).1,sep⟩
    obtain ⟨i,j,y,one,small,hy,dx⟩ := after.resolve_left endpt
    obtain ⟨size,carry⟩ := tail (P := P) hq le small dx big
    obtain ⟨w,hw,away⟩ := ih (k-q) (by omega) (by omega) size hy
    let F (r : Nat) := if r < q then f r else Seed.lift i j (w (r-q))
    refine ⟨F,?_,?_⟩
    · intro r hr
      unfold F
      split
      · exact (hf r (by omega)).1
      exact carry _ (hw _ (by omega))
    intro r s rs sk
    unfold F
    by_cases before : s < q
    · rw [ite_eq_left before,ite_eq_left (show r < q by omega)]
      exact sep _ _ rs before
    rw [ite_eq_right before]
    split
    · rename_i first
      have lt := (hf r first).2
      left
      change (f r).i < i+(w (s-q)).i
      omega
    exact (away _ _ (by omega) (by omega)).lifted i j

end IMark.Long.Cascade
