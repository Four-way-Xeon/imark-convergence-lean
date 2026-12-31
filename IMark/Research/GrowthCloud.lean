import IMark.Research.GrowthParity

/-!
# Uniform interval counts for exceptional smooth multiples

In an interval of length N ≤ 2^k there is at most one multiple
of 2^k and at most one multiple of 3^k. All other smooth images
of a set of exceptions come from one of k² pairs of exponents.
Compressing an interval along a fixed divisor preserves an upper
bound on its count. This gives a location-independent estimate.
-/

namespace IMark.Long.GrowthCloud

open Density

variable {f e : Nat → Nat} {i j n d a b k A B C N : Nat}

theorem add (f g : Nat → Nat) (A N : Nat) :
    total (fun n => f n+g n) A N = total f A N+total g A N := by
  induction N generalizing A with
  | zero => rfl
  | succ N ih => rw [total,ih,total,total]; omega

theorem const (A N c : Nat) : total (fun _ => c) A N = N*c := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih => rw [total,ih,Nat.succ_mul,Nat.add_comm]

theorem within (f : Nat → Nat) (lo : A ≤ a) (hi : a+n ≤ A+N) :
    total f a n ≤ total f A N := by
  rw [show N = a-A+(n+(A+N-a-n)) by omega,total_add,Nat.add_sub_of_le lo,total_add f a]
  omega

theorem item (f : Nat → Nat) (lo : A ≤ a) (hi : a < A+N) : f a ≤ total f A N := by
  simpa [total] using within f lo (show a+1 ≤ A+N by omega)

theorem mono {g : Nat → Nat} (h : ∀ n, A ≤ n → n < A+N → f n ≤ g n) :
    total f A N ≤ total g A N := by
  induction N generalizing A with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    rw [total,total]
    exact Nat.add_le_add (h A (by omega) (by omega)) (ih (fun _ l r => h _ (by omega) (by omega)))

theorem upper (h : ∀ n, A ≤ n → n < A+N → f n ≤ C) : total f A N ≤ N*C := by
  rw [← const A N C]
  exact mono h

theorem swap (F : Nat → Nat → Nat) (a n A N : Nat) :
    total (fun m => total (fun i => F i m) a n) A N =
      total (fun i => total (F i) A N) a n := by
  induction n generalizing a with
  | zero => simp only [total,const,Nat.mul_zero]
  | succ n ih =>
    simp only [total,add,ih]

def lift (d : Nat) (f : Nat → Nat) (n : Nat) := if d ∣ n then f (n/d) else 0

theorem lift_prefix (f : Nat → Nat) (d N : Nat) :
    total (lift d f) 1 N = total f 1 (N/d) := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [total_add,total,total,Nat.add_zero,Nat.add_comm 1 N,ih,lift]
    by_cases hd : d ∣ N+1
    · rw [ite_eq_left hd,Nat.succ_div_of_dvd hd,total_add,total,total,Nat.add_zero,
        Nat.add_comm 1 (N/d),Nat.add_zero]
      omega
    · rw [ite_eq_right hd,Nat.succ_div_of_not_dvd hd,Nat.add_zero]

theorem lift_interval (f : Nat → Nat) (d A N : Nat) :
    total (lift d f) (A+1) N = total f (A/d+1) ((A+N)/d-A/d) := by
  have le : A/d ≤ (A+N)/d := Nat.div_le_div_right (Nat.le_add_right _ _)
  have h := lift_prefix f d (A+N)
  rw [total_add,lift_prefix,Nat.add_comm 1 A,
    show (A+N)/d = A/d+((A+N)/d-A/d) from (Nat.add_sub_of_le le).symm] at h
  rw [total_add,Nat.add_comm 1 (A/d)] at h
  exact Nat.add_left_cancel h

theorem lift_le (h : ∀ a, total f (a+1) N ≤ C) (hd : 0 < d) (A : Nat) :
    total (lift d f) (A+1) N ≤ C := by
  rw [lift_interval]
  apply Nat.le_trans _ (h (A/d))
  apply within f (Nat.le_refl _)
  have incr : (A+N)/d ≤ A/d+N := by
    have le : A+N ≤ A+N*d := Nat.add_le_add_left (Nat.le_mul_of_pos_right N hd) A
    simpa only [Nat.add_mul_div_right _ _ hd] using Nat.div_le_div_right (c := d) le
  omega

theorem high_power (size : N ≤ d) (hd : 0 < d) (A : Nat) :
    total (lift d (fun _ => 1)) (A+1) N ≤ 1 := by
  rw [lift_interval,const,Nat.mul_one]
  have incr : (A+N)/d ≤ A/d+1 := by
    have le := Nat.div_le_div_right (c := d) (Nat.add_le_add_left size A)
    rwa [Nat.add_div_right _ hd] at le
  omega

def images (f : Nat → Nat) (k n : Nat) :=
  total (fun i => total (fun j => lift (2^i*3^j) f n) 0 k) 0 k

theorem images_le (h : ∀ a, total f (a+1) N ≤ C) (A k : Nat) :
    total (images f k) (A+1) N ≤ k*(k*C) := by
  unfold images
  rw [swap (fun i m => total (fun j => lift (2^i*3^j) f m) 0 k)]
  apply upper
  intro i _ _
  rw [swap (fun j m => lift (2^i*3^j) f m)]
  exact upper fun _ _ _ => lift_le h
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) _

theorem image_cost (hs : ∀ n, e n ≤ 1)
    (origin : ∀ n, 0 < n → e n = 1 → ∃ i j m, n = 2^i*3^j*m ∧ 0 < f m)
    (k n : Nat) (hn : 0 < n) :
    e n ≤ lift (2^k) (fun _ => 1) n + lift (3^k) (fun _ => 1) n + images f k n := by
  have cap := hs n
  by_cases h₂ : 2^k ∣ n
  · rw [lift,ite_eq_left h₂]; omega
  by_cases h₃ : 3^k ∣ n
  · simp only [lift,ite_eq_left h₃]; omega
  by_cases he : e n = 1
  · obtain ⟨i,j,m,eq,hf⟩ := origin n hn he
    have hi : i < k := by
      apply Nat.lt_of_not_ge
      intro h
      exact h₂ (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) ⟨3^j*m,by rw [← Nat.mul_assoc,← eq]⟩)
    have hj : j < k := by
      apply Nat.lt_of_not_ge
      intro h
      exact h₃ (Nat.dvd_trans (Nat.pow_dvd_pow 3 h) ⟨2^i*m,by rw [← Nat.mul_assoc,Nat.mul_comm (3^j),← eq]⟩)
    have pd : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have inside : lift (2^i*3^j) f n ≤ images f k n :=
      Nat.le_trans (item (fun b => lift (2^i*3^b) f n) (A := 0) (a := j) (by omega) (by omega))
        (item (fun a => total (fun b => lift (2^a*3^b) f n) 0 k) (A := 0) (a := i)
          (by omega) (by omega))
    rw [lift,ite_eq_left (show 2^i*3^j ∣ n from ⟨m,eq⟩),
      show n/(2^i*3^j) = m by rw [eq,Nat.mul_div_cancel_left _ pd]] at inside
    omega
  omega

/-- The interval start A is entirely unrestricted. -/
theorem cloud (hs : ∀ n, e n ≤ 1)
    (origin : ∀ n, 0 < n → e n = 1 → ∃ i j m, n = 2^i*3^j*m ∧ 0 < f m)
    (h : ∀ a, total f (a+1) N ≤ C) (size : N ≤ 2^k) (A : Nat) :
    total e (A+1) N ≤ 2+k*(k*C) := by
  apply Nat.le_trans (mono (A := A+1) (N := N) (fun n hn _ => image_cost hs origin k n (by omega)))
  rw [add,add]
  have ht := high_power size (Nat.pow_pos (by decide : 0 < 2)) A
  have hu := high_power (Nat.le_trans size (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k))
    (Nat.pow_pos (by decide)) A
  have hw := images_le h A k
  omega

end IMark.Long.GrowthCloud
