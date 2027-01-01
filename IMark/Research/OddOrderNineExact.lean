import IMark.Research.OddOrderNine

/-!
# Exact correspondence of late outcome errors under dilation by nine

If the larger game starts at b, its first multiple of nine is 9a
where a = ⌈b/9⌉. Binary seeds in either game stay legal for a ≥ v
and b ≥ 9v. Once the lower layers have stabilized, the set of all
possible outcome errors is exactly rescaled by nine.
-/

namespace IMark.Long.OddOrder.Nine
open Tracks ThirdLayers Sparse
variable {u v a b n c t : Nat}

/-- An outcome error is possible at this heap for some legal seed. -/
def Error (u v a n : Nat) := ∃ f, Legal u v a f ∧ ¬(f n=0 ↔ value u v n=0)

def Last (u v a t : Nat) := Error u v a (a+t) ∧ LocalBound u v a (t+1)

/-- The two starts place the first multiple of nine at 9a. -/
def Aligned (v a b : Nat) := 9*v≤b ∧ b≤9*a ∧ 9*a<b+9

theorem ceil (hb : 9*v≤b) : Aligned v ((b+8)/9) b := by unfold Aligned;omega

private theorem legal (g : ThirdTail.Cone u v) (l : v≤a) (seed : Nat → Nat) :
    ∃ f, Legal u v a f ∧ ∀ n, n<a+v → (f n=0 ↔ seed n=0) := by
  obtain ⟨f,h,_,early⟩ := extend g a (fun n => if seed n=0 then 0 else 1)
  refine ⟨f,⟨h,?_⟩,?_⟩
  · intro n left right
    have := g.pos
    have := g.lt
    rw [early n right]
    simp only [moves,ite_eq_left (show 0<v ∧ v≤n by omega),List.length_cons]
    split <;> omega
  intro n hn
  rw [early n hn]
  simp

theorem central (g : ThirdTail.Cone u v) (s : Aligned v a b) (d : 3 ∣ n) :
    Error (9*u) (9*v) b (9*n) ↔ Error u v a n := by
  obtain ⟨hb,lo,hi⟩ := s
  constructor
  · rintro ⟨f,h,bad⟩
    obtain ⟨q,p,init⟩ := legal g (a:=a) (by omega) (fun i => f (9*i))
    refine ⟨q,p,?_⟩
    rwa [trace g p.1 h.1 lo (fun m hm _ => (init m hm).symm) d,outcome g] at bad
  rintro ⟨q,p,bad⟩
  obtain ⟨f,h,init⟩ := legal (larger g) hb (fun i => q (i/9))
  refine ⟨f,h,?_⟩
  have eq (m : Nat) (hm : m<a+v) (_ : 3 ∣ m) : f (9*m)=0 ↔ q m=0 := by
    simpa only [Nat.mul_div_cancel_left _ (by decide : 0<9)] using init (9*m) (by omega)
  rwa [trace g p.1 h.1 lo eq d,outcome g]

def margin (u v : Nat) :=
  max (start (9*u) (9*v) 3 + 4*(9*v)) (9*(start u v 1+4*v+1))

theorem late_error (g : ThirdTail.Cone u v) (s : Aligned v a b) (l : b+margin u v≤n) :
    Error (9*u) (9*v) b n ↔ 9 ∣ n ∧ Error u v a (n/9) := by
  by_cases d : 27 ∣ n
  · obtain ⟨m,rfl⟩ := d
    rw [show 27*m=9*(3*m) by omega,central g s (Nat.dvd_mul_right 3 m),
      Nat.mul_div_cancel_left _ (by decide : 0<9)]
    exact ⟨fun h => ⟨Nat.dvd_mul_right _ _,h⟩,And.right⟩
  unfold Aligned at s
  unfold margin at l
  have du : 3^(2+1) ∣ 9*u := Nat.mul_dvd_mul_left 9 g.left
  have dv : 3^(2+1) ∣ 9*v := Nat.mul_dvd_mul_left 9 g.right
  have large : b+start (9*u) (9*v) 3+4*(9*v)≤n := by omega
  have small : a+start u v 1+4*v≤n/9 := by omega
  apply iff_of_false
  · rintro ⟨f,p,bad⟩
    exact bad (by rw [outside (same (larger g)) du dv p.1 d large])
  rintro ⟨e,f,p,bad⟩
  exact bad (by rw [outside (k:=0) (same g) g.left g.right p.1 (by omega) small])

theorem no_error (g : ThirdTail.Cone u v) :
    LocalBound u v a c ↔ ∀ n, a+c≤n → ¬Error u v a n := by
  constructor
  · rintro h n l ⟨f,p,bad⟩
    exact bad (h f _ p (real_legal g.pos g.lt _) n l)
  intro none f f' p q n l
  have h (f : Nat → Nat) (hf : Legal u v a f) : f n=0 ↔ value u v n=0 :=
    Classical.byContradiction (fun miss => none n l ⟨f,hf,miss⟩)
  exact (h _ p).trans (h _ q).symm

/-- Once the last possible error is late enough, its absolute position
is multiplied by nine. The delay acquires only the initial phase. -/
theorem last (g : ThirdTail.Cone u v) (s : Aligned v a b) (l : margin u v≤9*t) :
    Last (9*u) (9*v) b (9*t+(9*a-b)) ↔ Last u v a t := by
  have pa := s.2
  unfold Last
  rw [show b+(9*t+(9*a-b))=9*(a+t) by omega,late_error g s (by omega),
    Nat.mul_div_cancel_left _ (by decide : 0<9),no_error (larger g),no_error g]
  constructor
  · rintro ⟨⟨_,bad⟩,stop⟩
    refine ⟨bad,?_⟩
    intro n hn err
    apply stop (9*n) (by omega)
    rw [late_error g s (by omega),Nat.mul_div_cancel_left _ (by decide : 0<9)]
    exact ⟨Nat.dvd_mul_right _ _,err⟩
  rintro ⟨bad,stop⟩
  refine ⟨⟨Nat.dvd_mul_right _ _,bad⟩,?_⟩
  intro n hn err
  have ⟨d,e⟩ := (late_error g s (by omega)).mp err
  exact stop (n/9) (by omega) e

end IMark.Long.OddOrder.Nine
