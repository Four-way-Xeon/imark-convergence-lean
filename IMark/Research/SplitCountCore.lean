import IMark.Research.SplitCountModel

/-!
# A majority test for permanent outcome agreement

If two histories do not agree forever, every window of length v
before a late disagreement has to contain another disagreement.
The local count comparison can then be summed on aligned blocks.
-/

namespace IMark.Long.SplitCount

open Density Tracks Rank.Transfer.Check

variable {a b i j k m n t u v L : Nat} {f g : Nat → Nat} {s : Spec}

/-- A proof that the input clauses for the row are inconsistent. -/
def Verified (s : Spec) : Prop := s.Valid ∧ ∀ w : Env, (∀ k, Holds w (s.input k)) → False

def SameFrom (f g : Nat → Nat) (b : Nat) : Prop :=
  ∀ n, b ≤ n → (f n = 0 ↔ g n = 0)

theorem SameFrom.later (h : SameFrom f g b) (le : b ≤ t) : SameFrom f g t :=
  fun _ hn => h _ (Nat.le_trans le hn)

theorem history (hu : 0 < u) (hv : u < v)
    (hf : Follows u v a f) (hg : Follows u v a g) (le : a ≤ b)
    (eq : ∀ j, j < v → (f (b+j) = 0 ↔ g (b+j) = 0)) : SameFrom f g b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : b+v ≤ n
    · rw [zero_iff hf (by omega),zero_iff hg (by omega)]
      simp only [ne_eq]
      rw [not_congr (ih (n-v) (by omega) (by omega)),not_congr (ih (n-u) (by omega) (by omega))]
    have := eq (n-b) (by omega)
    rwa [Nat.add_sub_of_le hn] at this

/-- The test counts exactly the width displayed here. The offset is
relative to a base which is a multiple of the same width. -/
theorem Verified.local_test (proof : Verified s)
    (hf : Follows s.u s.v a f) (hg : Follows s.u s.v a g)
    (hb : 108 ≤ b) (align : s.width ∣ b) (before : a+s.v ≤ b)
    (half : 2*errors f g (b+s.offset) s.width ≤ s.width) :
    SameFrom f g (b+s.offset+s.width) := by
  apply Classical.byContradiction
  intro later
  have row := proof.1.1
  have rule : ∀ t, b ≤ t → ∀ h, h = f ∨ h = g →
      (h t = 0 ↔ h (t-s.v) ≠ 0 ∧ h (t-s.u) ≠ 0 ∧ 0 ∉ divValues s.u s.v t) := by
    rintro t ht _ (rfl|rfl)
    · exact zero_iff hf (by omega)
    exact zero_iff hg (by omega)
  have diff : ∀ t, t ≤ s.offset+s.width → ∃ k, k < s.v ∧
      ¬ (f (b+t+k) = 0 ↔ g (b+t+k) = 0) := by
    intro t ht
    apply Classical.byContradiction
    intro no
    have agree : SameFrom f g (b+t) := history (by omega) (by omega) hf hg (by omega)
      (fun j hj => Classical.byContradiction (fun bad => no ⟨j,hj,bad⟩))
    exact later (agree.later (by omega))
  have lim : errors f g (b+s.offset) s.width ≤ s.width/2 := by omega
  let x : Diagram s := ⟨⟨proof.1,b,align,hb,f,g,rule,diff⟩,lim⟩
  exact proof.2 x.env x.valid

theorem errors_append (f g : Nat → Nat) (a n m : Nat) :
    errors f g a (n+m) = errors f g a n + errors f g (a+n) m :=
  total_add _ _ _ _

theorem errors_range (h : a ≤ b) (h' : b+m ≤ a+n) :
    errors f g b m ≤ errors f g a n := by
  have sub := errors_append f g a (b-a) (m+(a+n-(b+m)))
  rw [errors_append f g (a+(b-a)),Nat.add_sub_of_le h,
    show b-a+(m+(a+n-(b+m))) = n by omega] at sub
  omega

theorem Verified.many (proof : Verified s)
    (hf : Follows s.u s.v a f) (hg : Follows s.u s.v a g)
    (hb : 108 ≤ b) (align : s.width ∣ b) (before : a+s.v ≤ b)
    (bad : ¬ SameFrom f g (b+s.offset+k*s.width)) :
    k*(s.width/2+1) ≤ errors f g (b+s.offset) (k*s.width) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at bad
    have enough : ¬ SameFrom f g (b+s.offset+k*s.width) :=
      fun h => bad (h.later (by omega))
    have prev := ih enough
    have fail : ¬ 2*errors f g (b+k*s.width+s.offset) s.width ≤ s.width := by
      intro ok
      have late := proof.local_test hf hg (b := b+k*s.width) (by omega)
        (Nat.dvd_add align (Nat.dvd_mul_left _ _)) (by omega) ok
      exact bad (late.later (by omega))
    rw [Nat.succ_mul,Nat.succ_mul,errors_append,show b+s.offset+k*s.width =
      b+k*s.width+s.offset by omega]
    omega

/-- The test may instead use an unaligned prefix starting at the
guess itself. Only the two incomplete end blocks are lost. -/
theorem Verified.prefix_test (proof : Verified s)
    (hf : Follows s.u s.v a f) (hg : Follows s.u s.v a g)
    (cap : s.width+s.offset+108 ≤ t) (size : t ≤ L)
    (room : L < 2*((L-t)/s.width*(s.width/2+1)))
    (half : 2*errors f g a L ≤ L) :
    SameFrom f g (a+L) := by
  let b := s.width*((a+108)/s.width+1)
  have pos := proof.1.2.1
  have hl : a+108 < b := Nat.lt_mul_div_succ _ pos
  have hr : b ≤ a+108+s.width := by
    unfold b
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let k := (L-t)/s.width
  have kr : k*s.width ≤ L-t := Nat.div_mul_le_self _ _
  have endpt : b+s.offset+k*s.width ≤ a+L := by omega
  apply Classical.byContradiction
  intro bad
  have row := proof.1.1
  have blocks := proof.many (k := k) hf hg (b := b) (by omega) (Nat.dvd_mul_right _ _)
    (by omega) (fun agree => bad (agree.later endpt))
  have h := Nat.le_trans blocks (errors_range (by omega : a ≤ b+s.offset) endpt)
  unfold k at h
  omega

theorem errors_le (f g : Nat → Nat) (a n : Nat) : errors f g a n ≤ n := by
  unfold errors
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total]
    have := ih (a+1)
    unfold mismatch at *
    split <;> omega

theorem SameFrom.cost (h : SameFrom f g a) (n : Nat) : errors f g a n = 0 := by
  unfold errors
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [total,mismatch,ite_eq_left (h a (Nat.le_refl _)),ih (h.later (by omega)),Nat.zero_add]

theorem SameFrom.prefix_bound (h : SameFrom f g (a+k)) (hk : k ≤ n) :
    errors f g a n ≤ k := by
  have e := errors_append f g a k (n-k)
  rw [Nat.add_sub_of_le hk,h.cost,Nat.add_zero] at e
  rw [e]
  exact errors_le _ _ _ _

end IMark.Long.SplitCount
