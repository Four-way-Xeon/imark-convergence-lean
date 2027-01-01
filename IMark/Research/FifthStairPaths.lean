import IMark.Research.FifthStairCheck

/-!
# Exact incoming and outgoing blocks at the cuts

For a marker X=dq the six-block window in the first game has
two extra free moves on its left. The second game alternates
eight and eleven blocks and uses two successive passages.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k q r s n e : Nat} {b c : Bool} {l : List Nat}

private theorem across {x : Raw t} {z : Code}
    (h : Run t k n (d t k*q) x (decode t z)) (g : Link t k b q r) :
    Run t k n (d t k*r) x (decode t (passage t b z)) := by
  have m := h.trans (g.run _)
  rwa [inverse] at m

private theorem incoming {a : Nat} (h : Before t k q e l) (ha : a+1<e) (x : Raw t) :
    Run t k (d t k*(q-e+a)+1) (d t k*q) x
      (decode t (prior t l e (a+1) (afterOne t x))) := by
  have u := just_after (k:=k) (q-e+a) x
  rw [after_ok,Nat.add_assoc (q-e)] at u
  exact u.trans (h.run ha _)

private theorem approach (h : Before t k q e l) (he : 0<e) (i : Nat)
    (hi : i<d t k) (x : Raw t) :
    Run t k (d t k*(q-e)-i) (d t k*q) x
      (decode t (prior t l e 0 (Nat.repeat (plain t) i x))) :=
  (just_before (by have := h.big;omega : 0<q-e) hi x).trans (h.run he _)

theorem rise14_path (ht : u t=1) (h : Before t k q 6 six)
    (g : Link t k b q r) (x : Raw t) :
    Until t k (d t k*(q-6)-2) (d t k*q+1) x=rise14 t b x := by
  have hd := large t k
  have run := (approach h (by decide) 2 (by omega) x).trans
    (stop_run g.pos g.front (i:=4) (by omega) _)
  exact run.until (by rw [v,ht] <;> omega)

theorem far14_path (ht : u t=1) (h : Before t k q 6 six)
    (g : Link t k b q r) (x : Raw t) :
    Until t k (d t k*(q-6)-1) (d t k*r-2-1) x=far14 t b x := by
  have hd := large t k
  have lt := g.lt
  have high := Nat.le_mul_of_pos_right (d t k) (by omega : 0<r)
  have run := (across (approach h (by decide) 1 (by omega) x) g).trans
    (stop_run (by omega) g.back (i:=0) (by omega) _)
  exact run.until (by rw [v,ht] <;> omega)

theorem early14_path (ht : u t=1) (h : Before t k q 6 six)
    (g : Link t k b q r) (x : Raw t) :
    Until t k (d t k*(q-6+1)) (d t k*r-2) x=early14 t b x := by
  have hd := large t k
  have lt := g.lt
  have high := Nat.le_mul_of_pos_right (d t k) (by omega : 0<r)
  have run := (across (h.run (a:=1) (by decide) x) g).trans
    (stop_run (by omega) g.back (i:=1) (by omega) _)
  exact run.until (by rw [v,ht] <;> omega)

theorem late14_path (ht : u t=1) (h : Before t k q 6 six)
    (g : Link t k b q r) (x : Raw t) :
    Until t k (d t k*(q-6+1)+1) (d t k*r+1-1) x=late14 t b x := by
  have hd := large t k
  have run := (across (incoming h (a:=1) (by decide) x) g).trans
    (stop_run (by have := g.lt;omega) g.back (i:=3) (by omega) _)
  exact run.until (by rw [v,ht] <;> omega)

theorem early23_path (ht : u t=2) (h : Before t k q (mult b) (many b c))
    (g : Link t k b q r) (x : Raw t) :
    Until t k (d t k*(q-mult b)) (d t k*r+1) x=early23 t b c x := by
  have hd := large t k
  have run := (across (h.run (a:=0) (by unfold mult;split <;> omega) x) g).trans
    (stop_run (by have := g.lt;omega) g.back (i:=3) (by omega) _)
  exact run.until (by rw [v,ht] <;> omega)

theorem late23_path (ht : u t=2) (h : Before t k q (mult b) (many b c))
    (g : Link t k b q r) (f : Link t k (!b) r s) (x : Raw t) :
    Until t k (d t k*(q-mult b)+1) (d t k*s+1-1) x=late23 t b c x := by
  have hd := large t k
  have run := (across (across (incoming h (a:=0) (by unfold mult;split <;> omega) x) g) f).trans
    (stop_run (by have := f.lt;omega) f.back (i:=2) (by omega) _)
  exact run.until (by rw [v,ht] <;> omega)

end IMark.Driven.Fifth.Stair
