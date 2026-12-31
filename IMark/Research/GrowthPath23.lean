import IMark.Research.GrowthLadder23

/-!
# Variable ratios on a single chain

A step can be a multiplication by 6 or 12. Multiplication by 24
is also allowed when the endpoint has zeros on both sides at
distance two. The proof uses only the true game recurrence.
-/

namespace IMark.Long.GrowthLadder23

open Tracks GrowthLadder

variable {m n x i j N c : Nat} {f : Nat → Nat}

/-- A left pair at 6m rules out a zero at m-1 for even m.
If it were zero, 3m-4 would be zero. The only way to keep 6m-5
and 6m-6 nonzero would then require zeros at both 6m-7 and 6m-9. -/
theorem Left.sixth (hm : 2 ≤ m) (even : 2 ∣ m) (b : Left (6*m)) :
    value 2 3 (m-1) ≠ 0 := by
  intro z
  have h₂ : value 2 3 (2*m-2) ≠ 0 := by
    intro p
    apply quotient_ne (.inl rfl) (by omega) _ z
    rwa [show 2*(m-1) = 2*m-2 by omega]
  have h₃ : value 2 3 (3*m-3) ≠ 0 := by
    intro p
    apply quotient_ne (.inr rfl) (by omega) _ z
    rwa [show 3*(m-1) = 3*m-3 by omega]
  have h₁ : value 2 3 (3*m-1) ≠ 0 := by
    apply quotient_ne (.inl rfl) (by omega)
    rw [show 2*(3*m-1) = 6*m-2 by omega]
    exact b.2
  have a := win (by omega) (by omega) h₁
  rw [show 3*m-1-2 = 3*m-3 by omega,show 3*m-1-3 = 3*m-4 by omega] at a
  have forced := a.resolve_left h₃
  have h₈ : value 2 3 (6*m-8) ≠ 0 := by
    intro p
    apply quotient_ne (.inl rfl) (by omega) _ forced
    rwa [show 2*(3*m-4) = 6*m-8 by omega]
  have h₅ := sub_u_ne (by decide) (by omega) b.1
  have h₆ := sub_v_ne (by decide) (by omega) b.1
  rw [show 6*m-3-2 = 6*m-5 by omega] at h₅
  rw [show 6*m-3-3 = 6*m-6 by omega] at h₆
  have v := win (by omega) (by omega) h₅
  rw [show 6*m-5-2 = 6*m-7 by omega,show 6*m-5-3 = 6*m-8 by omega] at v
  have h₉ := sub_u_ne (by decide) (by omega) (v.resolve_right h₈)
  apply h₆
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · rwa [show 6*m-6-3 = 6*m-7-2 by omega]
  · rwa [show 6*m-6-2 = 6*m-8 by omega]
  intro gate
  rcases gate_cases gate with ⟨_,bad⟩|⟨_,bad⟩
  · exact h₃ (by rwa [show 3*m-3 = (6*m-6)/2 by omega])
  exact h₂ (by rwa [show 2*m-2 = (6*m-6)/3 by omega])

theorem twelve (hm : 3 ≤ m) (hd : 3 ∣ m) (a : Left m) (b : Left (12*m)) :
    Left (2*m) ∧ Left (4*m) := by
  rw [show 12*m = 6*(2*m) by omega] at b
  have l := interpolate_of_win hm hd a (b.sixth (by omega) (by omega))
  exact ⟨l,by rw [show 4*m = 2*(2*m) by omega]; exact interpolate (by omega) (by omega) l b⟩

def Both (n : Nat) := value 2 3 (n-2) = 0 ∧ value 2 3 (n+2) = 0

theorem Both.quiet (hn : 2 ≤ n) (b : Both n) : Quiet n := by
  have l := sub_v_ne (by decide) (by omega) b.2
  have r := add_v_ne (by decide) b.1
  rw [show n+2-3 = n-1 by omega] at l
  rw [show n-2+3 = n+1 by omega] at r
  exact ⟨l,r⟩

theorem Both.half (hn : 2 ≤ n) (b : Both (2*n)) : Quiet n := by
  constructor
  · apply quotient_ne (.inl rfl) (by omega)
    rw [show 2*(n-1) = 2*n-2 by omega]
    exact b.1
  apply quotient_ne (.inl rfl) (by omega)
  rw [show 2*(n+1) = 2*n+2 by omega]
  exact b.2

theorem both_double (hm : 3 ≤ m) (hd : 3 ∣ m) (a : Left m) (b : Left (2*m)) :
    Both (2*m) := by
  refine ⟨b.2,(real_zero_iff (by decide) (by decide) (by omega)).mpr ⟨?_,?_,?_⟩⟩
  · rw [show 2*m+2-3 = 2*m-1 by omega]
    exact (b.quiet (by omega)).1
  · rw [Nat.add_sub_cancel]
    exact rule.live _ (by omega) (by omega) b
  intro gate
  rcases gate_cases gate with ⟨_,z⟩|⟨d,_⟩
  · rw [show (2*m+2)/2 = m+1 by omega] at z
    exact (a.quiet hm).2 z
  omega

/-- The optional longest edge has an extra local requirement. -/
def Link (m n : Nat) := n = 6*m ∨ n = 12*m ∨ (n = 24*m ∧ Both n)

theorem Link.double (hm : 6 ≤ m) (hd : 6 ∣ m)
    (a : Left m) (b : Left n) (edge : Link m n) : Both (2*m) := by
  apply both_double (by omega) (by omega) a
  rcases edge with rfl|rfl|⟨rfl,h⟩
  · exact interpolate (by omega) (by omega) a b
  · exact (twelve (by omega) (by omega) a b).1
  rw [show 24*m = 2*(12*m) by omega] at h
  exact (twelve (by omega) (by omega) a ((h.half (by omega)).left (by omega) (by omega))).1

structure Path (f : Nat → Nat) (N : Nat) : Prop where
  large : ∀ j, j ≤ N → 6 ≤ f j
  exact : ∀ j, j ≤ N → 6 ∣ f j
  left : ∀ j, j ≤ N → Left (f j)
  next : ∀ j, j < N → Link (f j) (f (j+1))

theorem Path.extend (h : Path f N) (hj : j < N) : Both (2*f j) :=
  (h.next j hj).double (h.large j (by omega)) (h.exact j (by omega))
    (h.left j (by omega)) (h.left (j+1) hj)

theorem Path.double (h : Path f (N+1)) : Path (fun j => 2*f j) N := by
  have big (j : Nat) (hj : j ≤ N) : 6 ≤ 2*f j := by have := h.large j (by omega); omega
  have div (j : Nat) (hj : j ≤ N) : 6 ∣ 2*f j := by have := h.exact j (by omega); omega
  refine ⟨big,div,fun j hj => ((h.extend (j := j) (by omega)).quiet (by have := big j hj; omega)).left
    (big j hj) (div j hj),?_⟩
  intro j hj
  have p := h.extend (j := j+1) (by omega)
  have q := h.next j (by omega)
  rcases q with q|q|⟨q,_⟩
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  exact .inr (.inr ⟨by omega,p⟩)

theorem Path.column (h : Path f N) (le : i+j ≤ N) : Left (2^i*f j) := by
  induction i generalizing N f with
  | zero => simpa using h.left j (by omega)
  | succ i ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact ih h.double (by omega)

private theorem prepend (a : Left x) (r : Run Left (6*x) N) : Run Left x (N+1) := by
  intro j hj
  cases j with
  | zero => simpa using a
  | succ j =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact r j (by omega)

private theorem Link.power (h : Link m n) : ∃ s, s ≤ 2 ∧ n = 6*(2^s*m) := by
  rcases h with rfl|rfl|⟨rfl,_⟩
  · exact ⟨0,by decide,by simp⟩
  · exact ⟨1,by decide,by rw [Nat.pow_one]; omega⟩
  exact ⟨2,by decide,by rw [show 2^2 = 4 by decide]; omega⟩

/-- Normalize a path of 2N edges to a length-N run on a single
diagonal. The initial anchor moves by a power of two. -/
theorem Path.extract (h : Path f (2*N)) :
    ∃ i, i ≤ 2*N ∧ Run Left (2^i*f 0) N := by
  induction N generalizing f with
  | zero =>
    refine ⟨0,by decide,?_⟩
    intro j hj
    have q := h.left 0 (by omega)
    simpa [show j = 0 by omega] using q
  | succ N ih =>
    have t : Path (fun j => f (j+1)) (2*N) :=
      ⟨fun j hj => h.large _ (by omega), fun j hj => h.exact _ (by omega),
       fun j hj => h.left _ (by omega), fun j hj => h.next _ (by omega)⟩
    obtain ⟨i,b,r⟩ := ih t
    obtain ⟨s,bs,eq⟩ := (h.next 0 (by omega)).power
    refine ⟨i+s,by omega,prepend (h.column (by omega)) ?_⟩
    change Run Left (2^i*f 1) N at r
    rw [eq,show 2^i*(6*(2^s*f 0)) = 6*(2^(i+s)*f 0) by rw [Nat.pow_add]; ac_rfl] at r
    exact r

theorem Path.lower (h : Path f (2*(i+j))) (bound : PaperBound 2 3 c) :
    5*((3*min (2^i) (3^j)-2)/2)+3 ≤ c := by
  obtain ⟨k,_,run⟩ := h.extract
  have lo := Nat.le_trans (h.large 0 (by omega))
    (Nat.le_mul_of_pos_left (f 0) (Nat.pow_pos (n := k) (by decide : 0 < 2)))
  have dv := Nat.dvd_mul_left_of_dvd (h.exact 0 (by omega)) (2^k)
  exact rule.lower (.inr ⟨rfl,rfl⟩) lo (by omega) run (Nat.le_refl _) bound

def LongPaths := ∀ N, ∃ f, Path f N

theorem paths_iff : LongPaths ↔ OffsetGrid.Unbounded 2 3 := by
  constructor
  · intro paths
    apply left_iff.mp
    intro N
    obtain ⟨f,h⟩ := paths (2*N)
    obtain ⟨k,_,r⟩ := h.extract
    exact ⟨_,Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
      (by have := h.large 0 (by omega); omega),r⟩
  intro large N
  obtain ⟨x,hx,r⟩ := left_iff.mpr large (N+1)
  refine ⟨fun j => 6^j*(6*x),?_,?_,r.shift,?_⟩
  · intro j _
    exact Nat.le_trans (by omega : 6 ≤ 6*x) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  · intro j _
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 6 x) _
  intro j _
  exact .inl (by rw [Nat.pow_succ]; ac_rfl)

end IMark.Long.GrowthLadder23
