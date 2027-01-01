import IMark.Research.FifthStairPaths

/-!
# Sharp jumps in absolute deadlines

Monotonicity transports the hard seed from the first start and
the universal reset from the last start to every interior start.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k q r s a : Nat} {b c : Bool} {F : Nat → Nat}

private theorem later (ex : (game t k).ExactWait F) {n y : Nat} (hn : v t≤n)
    (h : n-v t+F (n-v t)≤y) (small : a+v t≤n) :
    a+F a≤y := Nat.le_trans (ex.mono (by omega)) h

private theorem earlier (ex : (game t k).ExactWait F) {n y : Nat}
    (h : y≤n-v t+F (n-v t)) (big : n≤a+v t) :
    y≤a+F a := Nat.le_trans h (ex.mono (by omega))

private theorem previous {e : Nat} (lt : e<q) :
    d t k≤d t k*(q-e) ∧ d t k*(q-e)+e*d t k=d t k*q := by
  refine ⟨Nat.le_mul_of_pos_right _ (by omega),?_⟩
  rw [Nat.mul_comm e,← Nat.mul_add,Nat.sub_add_cancel (by omega)]

private theorem six_size {q : Nat} (h : 8≤q) (t : Kind) (k : Nat) :
    12≤d t k*(q-6) ∧ d t k*(q-6)+6*d t k=d t k*q ∧
    d t k*(q-6+1)+5*d t k=d t k*q := by
  have hd := large t k
  have eq := (previous (t:=t) (k:=k) (by omega : 6<q)).2
  have z := Nat.mul_le_mul_left (d t k) (show 2≤q-6 by omega)
  rw [Nat.mul_succ]
  omega

theorem rise14_le (ht : u t=1) (ex : (game t k).ExactWait F) (lo : 8≤q)
    (h : Before t k q 6 six) (g : Link t k b q r)
    (ha : a+6*d t k+6≤d t k*q) : a+F a≤d t k*q+1 := by
  have hw : v t=4 := by rw [v,ht]
  have := six_size lo t k
  have eq (x : Raw t) := (rise14_path ht h g x).trans (rise14_ok t ht b x)
  have endAt := deadline_le (n:=d t k*(q-6)-2) (y:=d t k*q+1) ex
    (by omega) (by omega) (fun x z => (eq x).trans (eq z).symm)
  exact later ex (by omega) endAt (by omega)

theorem far14_ge (ht : u t=1) (ex : (game t k).ExactWait F) (lo : 8≤q)
    (h : Before t k q 6 six) (g : Link t k b q r)
    (ha : d t k*q<a+6*d t k+6) : d t k*r-2≤a+F a := by
  have hw : v t=4 := by rw [v,ht]
  have hd := large t k
  have := six_size lo t k
  have qr := Nat.mul_le_mul_left (d t k) (by have := g.lt;omega : q≤r)
  obtain ⟨ok,ok',_,ne,_⟩ := low14_ok t ht b
  have cut := deadline_ge (n:=d t k*(q-6)-1) (y:=d t k*r-2) ex
    (by omega) (by omega) ok ok' (by rw [far14_path ht h g,far14_path ht h g];exact ne)
  exact earlier ex cut (by omega)

theorem early14_le (ht : u t=1) (ex : (game t k).ExactWait F) (lo : 8≤q)
    (h : Before t k q 6 six) (g : Link t k b q r)
    (ha : a+5*d t k+4≤d t k*q) : a+F a≤d t k*r-2 := by
  have hw : v t=4 := by rw [v,ht]
  have hd := large t k
  have := six_size lo t k
  have qr := Nat.mul_le_mul_left (d t k) (by have := g.lt;omega : q≤r)
  have eq (x : Raw t) := (early14_path ht h g x).trans (early14_ok t ht b x)
  have cut := deadline_le (n:=d t k*(q-6+1)) (y:=d t k*r-2) ex
    (by omega) (by omega) (fun x z => (eq x).trans (eq z).symm)
  exact later ex (by omega) cut (by omega)

theorem late14_ge (ht : u t=1) (ex : (game t k).ExactWait F) (lo : 8≤q)
    (h : Before t k q 6 six) (g : Link t k b q r)
    (ha : d t k*q<a+5*d t k+4) : d t k*r+1≤a+F a := by
  have hw : v t=4 := by rw [v,ht]
  have hd := large t k
  have := six_size lo t k
  have qr := Nat.mul_le_mul_left (d t k) (by have := g.lt;omega : q≤r)
  obtain ⟨ok,_,ok',_,ne⟩ := low14_ok t ht b
  have cut := deadline_ge (n:=d t k*(q-6+1)+1) (y:=d t k*r+1) ex
    (by omega) (by omega) ok ok' (by rw [late14_path ht h g,late14_path ht h g];exact ne)
  exact earlier ex cut (by omega)

theorem early23_le (ht : u t=2) (ex : (game t k).ExactWait F)
    (h : Before t k q (mult b) (many b c)) (g : Link t k b q r)
    (ha : a+mult b*d t k+3≤d t k*q) : a+F a≤d t k*r+1 := by
  have hw : v t=3 := by rw [v,ht]
  have hd := large t k
  have := previous (t:=t) (k:=k) h.big
  have qr := Nat.mul_le_mul_left (d t k) (by have := g.lt;omega : q≤r)
  have eq (x : Raw t) := (early23_path ht h g x).trans (early23_ok t ht b c x)
  have cut := deadline_le (n:=d t k*(q-mult b)) (y:=d t k*r+1) ex
    (by omega) (by omega) (fun x z => (eq x).trans (eq z).symm)
  exact later ex (by omega) cut (by omega)

theorem late23_ge (ht : u t=2) (ex : (game t k).ExactWait F)
    (h : Before t k q (mult b) (many b c)) (g : Link t k b q r) (f : Link t k (!b) r s)
    (ha : d t k*q<a+mult b*d t k+3) : d t k*s+1≤a+F a := by
  have hw : v t=3 := by rw [v,ht]
  have hd := large t k
  have := previous (t:=t) (k:=k) h.big
  have qs := Nat.mul_le_mul_left (d t k) (by have := g.lt;have := f.lt;omega : q≤s)
  obtain ⟨ok,ok',ne⟩ := low23_ok t ht b c
  have cut := deadline_ge (n:=d t k*(q-mult b)+1) (y:=d t k*s+1) ex
    (by omega) (by omega) ok ok'
    (by rw [late23_path ht h g f,late23_path ht h g f];exact ne)
  exact earlier ex cut (by omega)

end IMark.Driven.Fifth.Stair
