import IMark.Research.ThirdStops

/-!
# Every backward disagreement path meets a stopping position

In the low layers each step decreases n*u modulo four by one.
On multiples of the common factor A = 3^(a+1), each step decreases
(n/A)*x modulo twelve by one, where u = A*x. This holds for either
choice of subtraction at every step of the path.
-/

namespace IMark.Long.ThirdLayers

open Tracks ThirdResidues

variable {u v a j n m x y L : Nat} {P : Nat → Prop}

def Back (u v L : Nat) (P : Nat → Prop) :=
  ∀ n, L ≤ n → P n → P (n-u) ∨ P (n-v)

private theorem decrement {n p x k d : Nat} (le : p ≤ n) (unit : (p*x)%d = 1) :
    ((n-p)*x+(k+1))%d = (n*x+k)%d := by
  rw [show (n-p)*x+(k+1) = (n-p)*x+k+1 by omega,← unit,Nat.add_mod_mod,
    show (n-p)*x+k+p*x = n*x+k by rw [Nat.add_right_comm,← Nat.add_mul,Nat.sub_add_cancel le]]

private theorem low_path (g : Aligned u v a x y) (low : j ≤ a) (e : Exact j n)
    (b : Bool) (back : Back u v L P) (large : start u v (a+1) ≤ L)
    (late : L+11*v ≤ n) (err : P n) : ∃ m, L ≤ m ∧ P m ∧ Trigger u v b m := by
  have ⟨hu,hv,ou,ov,_,_⟩ := g.steps
  have div := Nat.pow_dvd_pow 3 (show j+1 ≤ a+1 by omega)
  have lu : 3^(j+1) ∣ u := Nat.dvd_trans div ⟨x,g.left⟩
  have lv : 3^(j+1) ∣ v := Nat.dvd_trans div ⟨y,g.right⟩
  have square : (u*u)%4 = 1 := by
    rw [Nat.mul_mod]
    have : u%4 = 1 ∨ u%4 = 3 := by omega
    rcases this with h|h <;> rw [h] <;> decide
  have cross : (v*u)%4 = 1 := by
    rw [Nat.mul_mod,ov,← Nat.mul_mod]
    exact square
  have path (k : Nat) (hk : k ≤ 3) :
      ∃ m, n ≤ m+k*v ∧ P m ∧ Exact j m ∧ (m*u+k)%4 = (n*u)%4 := by
    induction k with
    | zero => exact ⟨n,by omega,err,e,by simp⟩
    | succ k ih =>
      obtain ⟨m,sz,w,h,phase⟩ := ih (by omega)
      have d := Nat.mul_le_mul_right v hk
      rw [Nat.succ_mul] at d ⊢
      rcases back m (by omega) w with l|l
      · exact ⟨m-u,by omega,l,h.sub lu (by omega),
          (decrement (by omega) square).trans phase⟩
      exact ⟨m-v,by omega,l,h.sub lv (by omega),
        (decrement (by omega) cross).trans phase⟩
  obtain ⟨t,ht,stop⟩ := low_stop g low b
  let k := (n*u+4-t)%4
  obtain ⟨m,sz,w,h,phase⟩ := path k (by unfold k; omega)
  have := Nat.mul_le_mul_right v (show k ≤ 3 by unfold k; omega)
  exact ⟨m,by omega,w,stop m (by omega) h (by unfold k at phase; omega)⟩

private theorem top_path (g : Aligned u v a x y) (e : 3^(a+1) ∣ n)
    (b : Bool) (back : Back u v L P) (large : start u v (a+1) ≤ L)
    (late : L+11*v ≤ n) (err : P n) : ∃ m, L ≤ m ∧ P m ∧ Trigger u v b m := by
  have hv := g.steps.lt
  have ou := g.odd
  have nd := g.unit
  have sq : (x*x)%12 = 1 := by
    rw [Nat.mul_mod]
    have : x%12 = 1 ∨ x%12 = 5 ∨ x%12 = 7 ∨ x%12 = 11 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  have cross : (y*x)%12 = 1 := by rw [Nat.mul_mod,g.agree,← Nat.mul_mod]; exact sq
  let A := 3^(a+1)
  have pos : 0 < A := Nat.pow_pos (by decide)
  have l : u = A*x := g.left
  have r : v = A*y := g.right
  obtain ⟨q,eq⟩ := e
  change n = A*q at eq
  have path (k : Nat) (hk : k ≤ 11) :
      ∃ m, n ≤ A*m+k*v ∧ P (A*m) ∧ (m*x+k)%12 = (q*x)%12 := by
    induction k with
    | zero => exact ⟨q,by omega,by rwa [← eq],by simp⟩
    | succ k ih =>
      obtain ⟨m,sz,w,phase⟩ := ih (by omega)
      have d := Nat.mul_le_mul_right v hk
      rw [Nat.succ_mul] at d ⊢
      rcases back _ (by omega) w with p|p
      · have le : x ≤ m := Nat.le_of_mul_le_mul_left (by omega) pos
        refine ⟨m-x,?_,?_,(decrement le sq).trans phase⟩
        · rw [Nat.mul_sub_left_distrib]; omega
        rwa [Nat.mul_sub_left_distrib,← l]
      have le : y ≤ m := Nat.le_of_mul_le_mul_left (by omega) pos
      refine ⟨m-y,?_,?_,(decrement le cross).trans phase⟩
      · rw [Nat.mul_sub_left_distrib]; omega
      rwa [Nat.mul_sub_left_distrib,← r]
  obtain ⟨t,ht,stop⟩ := top_stop g b
  let k := (q*x+12-t)%12
  obtain ⟨m,sz,w,phase⟩ := path k (by unfold k; omega)
  have := Nat.mul_le_mul_right v (show k ≤ 11 by unfold k; omega)
  exact ⟨A*m,by omega,w,stop m (by change start u v (a+1) ≤ A*m; omega)
    (by unfold k at phase; omega)⟩

private theorem grade (a n : Nat) : 3^(a+1) ∣ n ∨ ∃ j ≤ a, Exact j n := by
  induction a with
  | zero =>
    by_cases e : 3^(0+1) ∣ n
    · exact .inl e
    exact .inr ⟨0,Nat.le_refl _,by simp,e⟩
  | succ a ih =>
    by_cases e : 3^(a+2) ∣ n
    · exact .inl e
    rcases ih with d|⟨j,l,h⟩
    · exact .inr ⟨a+1,Nat.le_refl _,d,e⟩
    exact .inr ⟨j,by omega,h⟩

theorem stop (g : Aligned u v a x y) (b : Bool) (back : Back u v L P)
    (large : start u v (a+1) ≤ L) (late : L+11*v ≤ n) (err : P n) :
    ∃ m, L ≤ m ∧ P m ∧ Trigger u v b m := by
  rcases grade a n with e|⟨j,l,e⟩
  · exact top_path g e b back large late err
  exact low_path g l e b back large late err

end IMark.Long.ThirdLayers
