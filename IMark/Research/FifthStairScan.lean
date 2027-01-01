import IMark.Research.FifthStairModel

/-!
# Concatenating the transformations between two markers

The variable p is a finite scale label. Increasing the scale once
means replacing a full row of children by the corresponding parent.
The scan at scale zero also acts on uncompressed memory words.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k n m a i j : Nat}

def scan (t : Kind) (k : Nat) (p : Level) (n : Nat) (x : Code) : Nat → Code
  | 0 => x
  | i+1 => effect t p (letter t k (n+i)) (scan t k p n x i)

def cut (t : Kind) (p : Level) (s : Letter) (a : Nat) (x : Code) : Nat → Code
  | 0 => x
  | i+1 => effect t p (child t s (a+i)) (cut t p s a x i)

theorem scan_add (t : Kind) (k : Nat) (p : Level) (n : Nat) (x : Code) (i j : Nat) :
    scan t k p n x (i+j)=scan t k p (n+i) (scan t k p n x i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,scan,ih,scan,Nat.add_assoc]

theorem cut_add (t : Kind) (p : Level) (s : Letter) (a : Nat) (x : Code) (i j : Nat) :
    cut t p s a x (i+j)=cut t p s (a+i) (cut t p s a x i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,cut,ih,cut,Nat.add_assoc]

theorem cut_zero (t : Kind) (p : Level) (s : Letter) (x : Code) (i : Nat) :
    cut t p s 0 x i=compose t p s x i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cut,Nat.zero_add,ih,compose]

theorem in_row (n : Nat) (p : Level) (x : Code) (hi : a+i≤d t k) :
    scan t k p (d t k*n+a) x i=cut t p (letter t k n) a x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [scan,Nat.add_assoc,at_digit n (by omega),ih (by omega),cut]

theorem rowPrefix (n : Nat) (p : Level) (x : Code) (hi : i≤d t k) :
    scan t k p (d t k*n) x i=compose t p (letter t k n) x i :=
  (in_row (a:=0) (i:=i) n p x (by omega)).trans (cut_zero _ _ _ _ _)

theorem row (t : Kind) (k n : Nat) (p : Level) (x : Code) :
    scan t k p (d t k*n) x (d t k)=effect t (up p) (letter t k n) x := by
  rw [rowPrefix n p x (Nat.le_refl _)]
  have e : level p.val=p := (by decide +kernel : ∀ j : Level, level j.val=j) p
  have r := lift t k p.val (letter t k n) x
  rwa [level,e] at r

theorem rows (t : Kind) (k n m : Nat) (p : Level) (x : Code) :
    scan t k p (d t k*n) x (d t k*m)=scan t k (up p) n x m := by
  induction m with
  | zero => rw [Nat.mul_zero];rfl
  | succ m ih =>
    rw [Nat.mul_succ,scan_add,← Nat.mul_add,row,ih,scan]

theorem scan_blocks (hn : 0<n) (hm : 0<m) (x : Raw t) :
    steps (stream t k) (d t k*n) (d t k*m) x=
      decode t (scan t k 0 n (encode t x) m) := by
  have first (q : Nat) (hq : 0<q) (y : Raw t) :
      steps (stream t k) (d t k*q) (d t k) y=
        decode t (effect t 0 (letter t k q) (encode t y)) := by
    have r := aligned_effect t k 0 q hq y
    rwa [show width t k 0=d t k from Nat.pow_one _] at r
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.mul_succ,steps_add,← Nat.mul_add,first _ (by omega),scan]
    by_cases h : m=0
    · subst m
      rw [Nat.mul_zero]
      rfl
    rw [ih (by omega),inverse]

def inside (t : Kind) (k : Nat) (p : Level) (q r : Nat) (x : Code) :=
  scan t k p (q+1) x (r-(q+1))

theorem grow {q r : Nat} (lt : q<r) (hj : j<d t k) (p : Level) (x : Code) :
    inside t k p (d t k*q+j) (d t k*r+j) x=
      compose t p (letter t k r) (inside t k (up p) q r
        (cut t p (letter t k q) (j+1) x (d t k-(j+1)))) j := by
  have f : d t k*r = d t k*(q+1)+d t k*(r-(q+1)) := by
    rw [← Nat.mul_add,Nat.add_sub_of_le lt]
  have g : d t k*q+j+1+(d t k-(j+1))=d t k*(q+1) := by
    rw [Nat.mul_succ];omega
  have l : d t k*r+j-(d t k*q+j+1) =
      (d t k-(j+1))+d t k*(r-(q+1))+j := by omega
  unfold inside
  rw [l,scan_add,scan_add,← Nat.add_assoc (d t k*q+j+1) _ _,g,← f,rowPrefix r p _ (by omega),rows,Nat.add_assoc _ j 1,
    in_row q p _ (by omega)]

end IMark.Driven.Fifth.Stair
