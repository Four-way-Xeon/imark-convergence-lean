import IMark.Research.SparseWaves

/-!
# Counting a disjoint family of ternary rays

The half-open interval [30m−6,90m−6) meets each sufficiently old
ray exactly once. The same count holds after any of the small shifts
in the two response formulas, since the centres are multiples of 15.
-/

namespace IMark.Long.SparseWaves

open Density
open scoped Classical

variable {P Q : Nat → Prop} {a b n m x y k l r s K : Nat}

noncomputable def bit (p : Prop) := if p then 1 else 0

noncomputable def part (P : Nat → Prop) (b x : Nat) := bit (P (x+b-3))

noncomputable def tally (P : Nat → Prop) (a n : Nat) := total (fun t => bit (P t)) a n

/-- Counts in aligned intervals with any shift from −3 through 6. -/
def Rate (P : Nat → Prop) (k : Nat) : Prop :=
  ∃ N, ∀ m, N ≤ m → ∀ b, b ≤ 9 → total (part P b) (30*m-6) (60*m) = k

theorem total_same {f g : Nat → Nat} (h : ∀ x, a ≤ x → x < a+n → f x = g x) :
    total f a n = total g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [total,total,h _ (by omega) (by omega),ih (fun x l r => h x (by omega) (by omega))]

theorem total_sum (f g : Nat → Nat) (a n : Nat) :
    total (fun t => f t + g t) a n = total f a n + total g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [total,ih,total,total]; omega

private theorem total_none {f : Nat → Nat} (h : ∀ x, a ≤ x → x < a+n → f x = 0) :
    total f a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [total,h _ (by omega) (by omega),ih (fun x l r => h x (by omega) (by omega))]

private theorem total_one {f : Nat → Nat} (lo : a ≤ y) (hi : y < a+n)
    (h : ∀ x, a ≤ x → x < a+n → f x = if x = y then 1 else 0) :
    total f a n = 1 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [total,h _ (by omega) (by omega)]
    split
    · rw [total_none (fun x l r => (h x (by omega) (by omega)).trans (ite_eq_right (by omega)))]
    · rw [ih (by omega) (by omega) (fun x l r => h x (by omega) (by omega))]

theorem Rate.congr (h : Rate P k) (e : ∀ x, P x ↔ Q x) : Rate Q k :=
  (show P = Q by funext x; exact propext (e x)) ▸ h

theorem Rate.union (a : Rate P k) (b : Rate Q l) (ne : ∀ x, P x → Q x → False) :
    Rate (fun x => P x ∨ Q x) (k+l) := by
  obtain ⟨M,ha⟩ := a
  obtain ⟨N,hb⟩ := b
  refine ⟨M+N,fun m hm t ht => ?_⟩
  rw [← ha m (by omega) t ht,← hb m (by omega) t ht,← total_sum]
  apply total_same
  intro x _ _
  by_cases hp : P (x+t-3)
  · have no : ¬ Q (x+t-3) := ne _ hp
    simp [part,bit,hp,no]
  simp [part,bit,hp]

/-- A ray specified by its starting centre. -/
def Ray (m x : Nat) : Prop := ∃ i, x = 3^i*m

private theorem between (hp : 0 < r) (hr : r ≤ 30*m) :
    ∃ x, Ray r x ∧ 30*m ≤ x ∧ x < 90*m := by
  have ex : ∃ i : Nat, 30*m ≤ 3^i*r :=
    ⟨30*m,Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
      (Nat.le_mul_of_pos_right _ hp)⟩
  obtain ⟨i,hi⟩ := ex
  induction i with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hi
    exact ⟨r,⟨0,by simp⟩,hi,by omega⟩
  | succ j ih =>
    by_cases b : 30*m ≤ 3^j*r
    · exact ih b
    exact ⟨3^(j+1)*r,⟨j+1,rfl⟩,hi,by rw [Nat.pow_succ',Nat.mul_assoc]; omega⟩

private theorem index_le (_hr : 0 < r) {i j : Nat} (a : 3^i*r < 90*m)
    (b : 30*m ≤ 3^j*r) : i ≤ j := by
  by_cases hi : j < i
  · have h := Nat.mul_le_mul_right r
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show j+1 ≤ i by omega))
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    omega
  omega

theorem ray_rate (hr : 0 < r) (hd : 15 ∣ r) : Rate (Ray r) 1 := by
  refine ⟨r,?_⟩
  intro m hm b hb
  obtain ⟨z,⟨j,rfl⟩,lz,hz⟩ := between hr (show r ≤ 30*m by omega)
  have d : 15 ∣ 3^j*r := Nat.dvd_mul_left_of_dvd hd _
  let y := 3^j*r+3-b
  apply total_one (y := y) (by unfold y; omega) (by unfold y; omega)
  intro x lx hx
  have iff : Ray r (x+b-3) ↔ x = y := by
    constructor
    · rintro ⟨i,hi⟩
      have di : 15 ∣ 3^i*r := Nat.dvd_mul_left_of_dvd hd _
      have ij := index_le hr (i := i) (by omega) lz
      have ji := index_le hr hz (j := i) (by omega)
      have eq : i = j := by omega
      subst i
      unfold y
      omega
    · intro eq
      exact ⟨j,by unfold y at eq; omega⟩
  simp only [part,bit,iff]

/-- Two representations with the same scale have equal primitive parts. -/
theorem unique_part (hK : 0 < K) (hr : ¬ 3 ∣ r) (hs : ¬ 3 ∣ s)
    (p : Ray (K*r) x) (q : Ray (K*s) x) : r = s := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  have eq : 3^i*r = 3^j*s := Nat.eq_of_mul_eq_mul_left hK (by
    rw [Nat.mul_left_comm K _ r,Nat.mul_left_comm K _ s,← hi,← hj])
  clear hi hj
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using eq
    | succ j =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      exact False.elim (hr ⟨_,eq⟩)
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      exact False.elim (hs ⟨_,eq.symm⟩)
    | succ j =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at eq
      exact ih j (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq)

def Origins (K : Nat) (f : Nat → Nat) (k x : Nat) :=
  ∃ i, i < k ∧ x = K*f i

abbrev Bundle (K : Nat) (f : Nat → Nat) (k : Nat) := Rays (Origins K f k)

variable {f : Nat → Nat}

theorem bundle_iff : Bundle K f k x ↔ ∃ i, i < k ∧ Ray (K*f i) x := by
  constructor
  · rintro ⟨m,j,⟨i,hi,rfl⟩,e⟩
    exact ⟨i,hi,j,e⟩
  · rintro ⟨i,hi,j,e⟩
    exact ⟨_,j,⟨i,hi,rfl⟩,e⟩

structure Primitive (f : Nat → Nat) : Prop where
  positive : ∀ i, 0 < f i
  free : ∀ i, ¬ 3 ∣ f i
  distinct : ∀ i j, f i = f j → i = j

theorem bundle_rate (hK : 0 < K) (hd : 15 ∣ K) (p : Primitive f) (k : Nat) :
    Rate (Bundle K f k) k := by
  induction k with
  | zero =>
    refine ⟨0,fun m _ b _ => total_none ?_⟩
    intro x _ _
    simp [part,bit,bundle_iff]
  | succ k ih =>
    have next := ray_rate (Nat.mul_pos hK (p.positive k)) (Nat.dvd_mul_right_of_dvd hd _)
    have off (x) (a : Bundle K f k x) (b : Ray (K*f k) x) : False := by
      obtain ⟨i,hi,r⟩ := bundle_iff.mp a
      have := p.distinct i k (unique_part hK (p.free _) (p.free _) r b)
      omega
    refine (ih.union next off).congr ?_
    intro x
    rw [bundle_iff,bundle_iff]
    constructor
    · rintro (⟨i,l,h⟩|h)
      · exact ⟨i,by omega,h⟩
      exact ⟨k,by omega,h⟩
    · rintro ⟨i,l,h⟩
      by_cases e : i = k
      · exact .inr (e ▸ h)
      exact .inl ⟨i,by omega,h⟩

theorem ray_scale {d : Nat} (hd : 0 < d) :
    d ∣ x ∧ Ray r (x/d) ↔ Ray (d*r) x := by
  constructor
  · rintro ⟨h,j,e⟩
    exact ⟨j,by rw [Nat.mul_left_comm _ d,← e,Nat.mul_div_cancel' h]⟩
  · rintro ⟨j,rfl⟩
    rw [Nat.mul_left_comm _ d,Nat.mul_div_cancel_left _ hd]
    exact ⟨Nat.dvd_mul_right _ _,j,rfl⟩

theorem twice_bundle : Twice (Bundle K f k) x ↔ Bundle (2*K) f k x := by
  rw [Twice,bundle_iff,bundle_iff]
  constructor
  · rintro ⟨d,i,b,h⟩
    exact ⟨i,b,by rw [Nat.mul_assoc]; exact (ray_scale (by decide)).mp ⟨d,h⟩⟩
  · rintro ⟨i,b,h⟩
    rw [Nat.mul_assoc] at h
    obtain ⟨d,e⟩ := (ray_scale (by decide : 0 < 2)).mpr h
    exact ⟨d,i,b,e⟩

/-- Ordinary zeros have exactly two representatives per five heaps. -/
def ordinary (u t : Nat) := t%5 = u ∨ t%5 = 5-u

theorem ordinary_count (hu : s=1 ∨ s=2) (a m : Nat) :
    tally (ordinary s) a (60*m) = 24*m := by
  have block (t : Nat) : tally (ordinary s) t 5 = 2 := by
    have h : t%5=0 ∨ t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 := by omega
    simp only [tally,total,ordinary,bit]
    grind
  have line (n : Nat) : tally (ordinary s) a (5*n) = 2*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Nat.mul_succ 2]
      unfold tally at block ih ⊢
      rw [total_add,ih,block]
  rw [show 60*m = 5*(12*m) by omega,line]
  omega

end IMark.Long.SparseWaves
