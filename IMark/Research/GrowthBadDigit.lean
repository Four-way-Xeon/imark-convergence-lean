import IMark.Research.ComplexityAutomatic

/-!
# Digit predicates with a finite collection of prefix states

The state at zero is included. Closure under dilation uses a vector
of possible carries. Division uses one extra remainder. These lemmas
also work when a predicate has a finite exceptional prefix.
-/

namespace IMark.Long.GrowthBad

open Complexity

variable {b d k m n : Nat} {P Q : Nat → Prop} {f : Nat → Nat}

def Readable (b : Nat) (P : Nat → Prop) : Prop :=
  ∃ K, ∃ tag : Nat → Fin K,
    (∀ {x y}, tag x = tag y → (P x ↔ P y)) ∧
    ∀ {x y}, tag x = tag y → ∀ i < b, tag (b*x+i) = tag (b*y+i)

namespace Readable

private def pack {i j : Nat} (x : Fin i) (y : Fin j) : Fin (i*j) :=
  ⟨x.val+i*y.val,pair_lt x.isLt y.isLt⟩

private theorem unpack {i j : Nat} {x x' : Fin i} {y y' : Fin j}
    (e : pack x y = pack x' y') : x = x' ∧ y = y' := by
  obtain ⟨a,c⟩ := pair_unique x.isLt x'.isLt (congrArg Fin.val e)
  exact ⟨Fin.ext a,Fin.ext c⟩

theorem from_machine (au : Automatic b f) (r : Nat → Prop) :
    Readable b (fun x => r (f x)) := by
  obtain ⟨K,⟨M⟩⟩ := au
  let tag (n : Nat) : Fin (K+1) := ⟨if n = 0 then K else (M.state n).val,
    by have := (M.state n).isLt;split <;> omega⟩
  have unpacked {x y} (h : tag x = tag y) :
      x = y ∨ (0 < x ∧ 0 < y ∧ M.state x = M.state y) := by
    have e := congrArg Fin.val h
    have := (M.state x).isLt
    have := (M.state y).isLt
    simp only [tag] at e
    split at e <;> split at e <;> first | omega | exact .inr ⟨by omega,by omega,Fin.ext e⟩
  refine ⟨_,tag,?_,?_⟩
  · intro x y h
    rcases unpacked h with rfl|⟨hx,hy,e⟩
    · rfl
    dsimp only
    rw [M.correct _ hx,M.correct _ hy,e]
  intro x y h i hi
  rcases unpacked h with rfl|⟨hx,hy,e⟩
  · rfl
  have p := Nat.mul_pos (by omega : 0 < b) hx
  have q := Nat.mul_pos (by omega : 0 < b) hy
  have st : M.state (b*x+i) = M.state (b*y+i) :=
    (M.update x hx ⟨i,hi⟩).trans (by rw [e];exact (M.update y hy ⟨i,hi⟩).symm)
  simp only [tag,st,show b*x+i ≠ 0 by omega,show b*y+i ≠ 0 by omega,↓reduceIte]

theorem machine (h : Readable b P) (read : ∀ m n, (P m ↔ P n) → f m = f n) :
    Automatic b f := by
  classical
  obtain ⟨K,tag,out,next⟩ := h
  let rep (s : Fin K) := if e : ∃ n, tag n = s then Classical.choose e else 0
  have restore (n : Nat) : tag n = tag (rep (tag n)) := by
    have hit : ∃ x, tag x = tag n := ⟨n,rfl⟩
    unfold rep
    rw [dite_eq_left hit]
    exact (Classical.choose_spec hit).symm
  exact ⟨K,⟨tag,fun s i => tag (b*rep s+i.val),fun s => f (rep s),
    fun n _ i => next (restore n) _ i.isLt,fun n _ => read _ _ (out (restore n))⟩⟩

theorem constant (p : Prop) : Readable b (fun _ => p) :=
  ⟨1,fun _ => 0,fun _ => Iff.rfl,fun _ _ _ => rfl⟩

theorem combine (a : Readable b P) (c : Readable b Q) (op : Prop → Prop → Prop) :
    Readable b (fun n => op (P n) (Q n)) := by
  obtain ⟨i,s,r,u⟩ := a
  obtain ⟨j,t,w,v⟩ := c
  refine ⟨i*j,fun n => pack (s n) (t n),?_,?_⟩
  · intro x y e
    obtain ⟨f,g⟩ := unpack e
    dsimp only
    rw [propext (r f),propext (w g)]
  intro x y e d hd
  obtain ⟨f,g⟩ := unpack e
  dsimp only
  rw [u f d hd,v g d hd]

theorem and (a : Readable b P) (c : Readable b Q) :
    Readable b (fun n => P n ∧ Q n) := a.combine c And

theorem or (a : Readable b P) (c : Readable b Q) :
    Readable b (fun n => P n ∨ Q n) := a.combine c Or

theorem imp (a : Readable b P) (c : Readable b Q) :
    Readable b (fun n => P n → Q n) := a.combine c (fun p q => p → q)

theorem neg (a : Readable b P) : Readable b (fun n => ¬P n) :=
  a.combine a (fun p _ => ¬p)

theorem congr (a : Readable b P) (same : ∀ n, Q n ↔ P n) : Readable b Q := by
  rwa [show Q = P from funext (fun n => propext (same n))]

theorem tail (a : Readable b P) (k : Nat) (same : ∀ n, k ≤ n → (Q n ↔ P n)) :
    Readable b Q := by
  obtain ⟨i,s,r,u⟩ := a
  let tick (n : Nat) : Fin (k+1) := ⟨min n k,by omega⟩
  refine ⟨(k+1)*i,fun n => pack (tick n) (s n),?_,?_⟩
  · intro x y e
    obtain ⟨f,g⟩ := unpack e
    have h : min x k = min y k := congrArg Fin.val f
    by_cases p : x = y
    · rw [p]
    rw [same x (by omega),same y (by omega),r g]
  intro x y e d hd
  obtain ⟨f,g⟩ := unpack e
  have h : min x k = min y k := congrArg Fin.val f
  have step : tick (b*x+d) = tick (b*y+d) := by
    apply Fin.ext
    change min _ _ = min _ _
    by_cases eq : x = y
    · rw [eq]
    have := Nat.le_mul_of_pos_left x (by omega : 0 < b)
    have := Nat.le_mul_of_pos_left y (by omega : 0 < b)
    omega
  dsimp only
  rw [step,u g d hd]

theorem residue (hd : 0 < d) (r : Nat) : Readable b (fun n => n%d = r) := by
  refine ⟨d,fun n => ⟨n%d,Nat.mod_lt _ hd⟩,?_,?_⟩
  · intro x y e
    have h : x%d = y%d := congrArg Fin.val e
    dsimp only
    rw [h]
  intro x y e i _
  have h : x%d = y%d := congrArg Fin.val e
  apply Fin.ext
  change (b*x+i)%d = (b*y+i)%d
  rw [Nat.add_mod,Nat.mul_mod,h,← Nat.mul_mod,← Nat.add_mod]

theorem divides (hd : 0 < d) : Readable b (fun n => d ∣ n) :=
  (residue hd 0).congr (fun _ => Nat.dvd_iff_mod_eq_zero)

theorem next (a : Readable b P) : Readable b (fun n => P (n+1)) := by
  obtain ⟨i,s,r,u⟩ := a
  refine ⟨i*i,fun n => pack (s n) (s (n+1)),fun h => r (unpack h).2,?_⟩
  intro x y e d hd
  obtain ⟨f,g⟩ := unpack e
  dsimp only
  rw [u f d hd]
  by_cases le : d+1 < b
  · rw [Nat.add_assoc,Nat.add_assoc (b*y) d 1,u f _ le]
  rw [show b*x+d+1 = b*(x+1)+0 by rw [Nat.mul_succ];omega,
    show b*y+d+1 = b*(y+1)+0 by rw [Nat.mul_succ];omega,u g 0 (by omega)]

theorem shift (a : Readable b P) (k : Nat) : Readable b (fun n => P (n+k)) := by
  induction k with
  | zero => exact a
  | succ k ih => exact ih.next.congr fun n => by rw [show n+(k+1) = n+1+k by omega]

theorem prev (a : Readable b P) : Readable b (fun n => P (n-1)) := by
  obtain ⟨i,s,r,u⟩ := a
  let tag (x : Nat) : Fin 2 := ⟨min x 1,by omega⟩
  refine ⟨2*(i*i),fun x => pack (tag x) (pack (s x) (s (x-1))),
    fun h => r (unpack (unpack h).2).2,?_⟩
  intro x y e d hd
  obtain ⟨h,t⟩ := unpack e
  obtain ⟨f,g⟩ := unpack t
  have hh : min x 1 = min y 1 := congrArg Fin.val h
  by_cases eq : x = y
  · rw [eq]
  have hx := Nat.mul_pos (by omega : 0 < b) (by omega : 0 < x)
  have hy := Nat.mul_pos (by omega : 0 < b) (by omega : 0 < y)
  have st : tag (b*x+d) = tag (b*y+d) := by apply Fin.ext;unfold tag;dsimp;omega
  dsimp only
  rw [st,u f d hd]
  by_cases z : d = 0
  · subst d
    have := Nat.le_mul_of_pos_right b (by omega : 0 < x)
    have := Nat.le_mul_of_pos_right b (by omega : 0 < y)
    rw [show b*x+0-1 = b*(x-1)+(b-1) by rw [Nat.mul_sub,Nat.mul_one];omega,
      show b*y+0-1 = b*(y-1)+(b-1) by rw [Nat.mul_sub,Nat.mul_one];omega,
      u g (b-1) (by omega)]
  rw [show b*x+d-1 = b*x+(d-1) by omega,show b*y+d-1 = b*y+(d-1) by omega,
    u f (d-1) (by omega)]

theorem back (a : Readable b P) (k : Nat) : Readable b (fun n => P (n-k)) := by
  induction k with
  | zero => exact a
  | succ k ih => exact ih.prev.congr fun n => by rw [show n-(k+1) = n-1-k by omega]

private theorem longDivision (hd : 0 < d) (hi : m < b) (n : Nat) :
    (b*n+m)%d = (b*(n%d)+m)%d ∧
    (b*n+m)/d = b*(n/d)+(b*(n%d)+m)/d ∧ (b*(n%d)+m)/d < b := by
  have eq : b*n+m = b*(n%d)+m+d*(b*(n/d)) := by
    have e := congrArg (b * ·) (Nat.div_add_mod n d)
    rw [Nat.mul_add,Nat.mul_left_comm b d] at e
    omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hd,Nat.div_lt_iff_lt_mul hd]
  have e := Nat.mul_le_mul_left b (Nat.mod_lt n hd)
  rw [Nat.mul_succ] at e
  omega

theorem divide (a : Readable b P) (hd : 0 < d) : Readable b (fun n => P (n/d)) := by
  obtain ⟨i,s,r,u⟩ := a
  let rem (n : Nat) : Fin d := ⟨n%d,Nat.mod_lt _ hd⟩
  refine ⟨d*i,fun n => pack (rem n) (s (n/d)),fun h => r (unpack h).2,?_⟩
  intro x y e j hj
  obtain ⟨f,g⟩ := unpack e
  have h : x%d = y%d := congrArg Fin.val f
  obtain ⟨rx,qx,_⟩ := longDivision hd hj x
  obtain ⟨ry,qy,hy⟩ := longDivision hd hj y
  have same : rem (b*x+j) = rem (b*y+j) := by
    apply Fin.ext
    change (b*x+j)%d = (b*y+j)%d
    rw [rx,ry,h]
  dsimp only
  rw [same,qx,qy,h,u g _ hy]

private theorem vector {i : Nat} (s : Nat → Nat → Fin i) (d : Nat) :
    ∃ K, ∃ t : Nat → Fin K, ∀ x y, t x = t y ↔ ∀ k, k < d → s x k = s y k := by
  induction d with
  | zero => exact ⟨1,fun _ => 0,fun _ _ => by simp⟩
  | succ d ih =>
    obtain ⟨K,t,h⟩ := ih
    refine ⟨K*i,fun x => pack (t x) (s x d),?_⟩
    intro x y
    constructor
    · intro e k hk
      obtain ⟨f,g⟩ := unpack e
      by_cases eq : k = d
      · rwa [eq]
      exact (h x y).mp f k (by omega)
    intro he
    dsimp only
    rw [(h x y).mpr (fun k hk => he k (by omega)),he d (by omega)]

theorem times (a : Readable b P) (hd : 0 < d) : Readable b (fun n => P (d*n)) := by
  obtain ⟨i,s,r,u⟩ := a
  obtain ⟨K,t,h⟩ := vector (fun x k => s (d*x+k)) d
  refine ⟨K,t,?_,?_⟩
  · intro x y e
    exact r ((h x y).mp e 0 hd)
  intro x y e j hj
  apply (h _ _).mpr
  intro k hk
  have bd : (d*j+k)/b < d := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have c := Nat.mul_le_mul_left d hj
    rw [Nat.mul_succ] at c
    omega
  have eq (z : Nat) : d*(b*z+j)+k = b*(d*z+(d*j+k)/b)+(d*j+k)%b := by
    rw [Nat.mul_add,Nat.mul_add b (d*z),Nat.add_assoc (b*(d*z)),Nat.div_add_mod,
      Nat.mul_left_comm d b,Nat.add_assoc]
  rw [eq,eq,u ((h _ _).mp e _ bd) _ (Nat.mod_lt _ (by omega))]

end Readable

end IMark.Long.GrowthBad
