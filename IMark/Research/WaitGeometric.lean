import IMark.Research.WaitRays

/-!
# From loops to explicit sequences of integer starts

Every rational limit is realized by infinitely many *exact* collinear
points on a geometric family. The additive offset is the same at
every member, without rounding the ordinate.
-/

namespace IMark.Driven.Joint

open Height Slope

variable {F : Nat → Nat} {b p q : Nat} {z : Int}

/-- The increments of both coordinates share the same geometric sum.
For an upper edge the error is q*c-p*a, and on a lower edge its sign
is reversed. -/
def Geometric (b : Nat) (F : Nat → Nat) (hi : Bool) (p q : Nat) (z : Int) :=
  ∃ a c d e x y : Nat, 0<d ∧ 0<x ∧ p*x=q*y ∧ value (edge hi (p,q)) a c=z ∧
    ∀ k, F (a+scale b d e k*x)=c+scale b d e k*y

private theorem incremental {a c m x y : Nat} {hi : Bool} (hm : 0<m)
    (e : value (edge hi (p,q)) (a+m*x) (c+m*y) = value (edge hi (p,q)) a c) :
    p*x=q*y := by
  apply Nat.eq_of_mul_eq_mul_left hm
  cases hi
  · rw [score_lower,score_lower,Nat.mul_add,Nat.mul_add q,Nat.mul_left_comm p m,
      Nat.mul_left_comm q m] at e
    omega
  rw [score_upper,score_upper,Nat.mul_add,Nat.mul_add p,Nat.mul_left_comm p m,
    Nat.mul_left_comm q m] at e
  omega

theorem geometric (hb : 0<b) {hi : Bool} (h : OnLine b F (edge hi (p,q)) z) :
    Geometric b F hi p q z := by
  obtain ⟨w,live,inc,path⟩ := h
  let r := rate w.stem w.loop
  let a := fst (w.stem++w.tail)
  let c := snd (w.stem++w.tail)
  let mul := scale b w.loop.length w.tail.length
  have form (k : Nat) :
      fst (w.path k)=a+mul k*r.2 ∧ snd (w.path k)=c+mul k*r.1 :=
    increments hb w.stem w.loop w.tail k
  have first : fst (w.path 0)=a ∧ snd (w.path 0)=c := by
    simp only [Circuit.path,copies,List.nil_append,a,c,and_self]
  have cost (k : Nat) :
      value (edge hi (p,q)) (fst (w.path k)) (snd (w.path k))=z := (path k).2
  have base := cost 0
  rw [first.1,first.2] at base
  have up := inc 0
  rw [first.1,(form 1).1] at up
  have pos : 0<mul 1*r.2 := by omega
  refine ⟨a,c,w.loop.length,w.tail.length,r.2,r.1,live,Nat.pos_of_mul_pos_left pos,?_,base,?_⟩
  · apply incremental (a:=a) (c:=c) (hi:=hi) (Nat.pos_of_mul_pos_right pos)
    rw [← (form 1).1,← (form 1).2,base,cost]
  intro k
  change F (a+mul k*r.2)=c+mul k*r.1
  rw [← (form k).1,← (form k).2]
  exact (path k).1

theorem rational_ray (hb : 1<b) (auto : Synchronized b F) (drop : ∀ a, F a≤F (a+1)+1)
    (lim : LimitRatio F p q) :
    ∃ z, Geometric b F true p q z := by
  obtain ⟨⟨r,s,m,up⟩,⟨t,v,n,lo⟩⟩ := rational_slopes hb auto
  obtain ⟨_,_,A,read⟩ := auto
  obtain ⟨z,_,hit⟩ := closed_ray hb read drop lo up (lim.ge lo.2.1) (lim.le up.2.1)
  exact ⟨z,geometric (by omega) hit⟩

end IMark.Driven.Joint
