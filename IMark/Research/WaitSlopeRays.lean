import IMark.Research.WaitSlopeBound

/-!
# An exact infinite family for each candidate slope

For k copies of the loop the input and output increments are q and p
times the same geometric sum. In particular q*F(x)-p*x is constant
along the family. The initial point comes from a short accepting
suffix. Its error fits the same budget as the global bound, since
the slope was extracted from the increment of the prefix itself.
-/

namespace IMark.Driven.Joint.Slope

variable {b : Nat} {Q : Type} {F : Nat → Nat} {r : Rate}
  {u v t : Word b}

def geom (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => geom d k + d^k

theorem geom_eq {d : Nat} (hd : 0 < d) (k : Nat) : (d-1)*geom d k + 1 = d^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom,Nat.mul_add,Nat.add_right_comm,ih,Nat.pow_succ,Nat.mul_comm (d^k) d]
    rw [Nat.add_comm,← Nat.succ_mul, show (d-1).succ=d by omega]

theorem geom_le {d : Nat} (hd : 0 < d) (k : Nat) : k ≤ geom d k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [geom]
    exact Nat.add_le_add ih (Nat.pow_pos hd)

theorem copies_length (v : Word b) (k : Nat) : (copies v k).length=v.length*k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

def scale (b d e k : Nat) := b^e*geom (b^d) k

theorem scale_le (hb : 0 < b) (d e k : Nat) : k ≤ scale b d e k :=
  Nat.le_trans (geom_le (Nat.pow_pos hb) _) (Nat.le_mul_of_pos_left _ (Nat.pow_pos hb))

theorem scale_succ (v t : Word b) (k : Nat) :
    scale b v.length t.length (k+1) =
      scale b v.length t.length k + b^(copies v k++t).length := by
  unfold scale
  rw [geom,Nat.mul_add,List.length_append,copies_length,Nat.add_comm (v.length*k),
    Nat.pow_add,Nat.pow_mul]

theorem increments (hb : 0 < b) (u v t : Word b) (k : Nat) :
    fst (u++(copies v k++t)) = fst (u++t) + scale b v.length t.length k*(rate u v).2 ∧
    snd (u++(copies v k++t)) = snd (u++t) + scale b v.length t.length k*(rate u v).1 := by
  induction k with
  | zero => simp [copies,scale,geom]
  | succ k ih =>
    rw [copies,List.append_assoc,← List.append_assoc u,fst_increment hb,snd_increment hb,
      ih.1,ih.2,scale_succ v t,Nat.add_mul,Nat.add_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact ⟨rfl,rfl⟩

private theorem right_error {x y dx dy a c m k : Nat} (lo : dx ≤ m) (hi : c ≤ k) :
    (m*x+dx)*(k*y+c) ≤ (m*y+dy)*(k*x+a)+((m*y+dy)+(m*x+dx))*k := by
  have head : (m*x+dx)*y ≤ (m*y+dy)*x+(m*y+dy) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm m x y]
    have := Nat.mul_le_mul_right y lo
    omega
  have left := Nat.mul_le_mul_left k head
  have tail := Nat.mul_le_mul_left (m*x+dx) hi
  rw [Nat.mul_add k,Nat.mul_left_comm k,Nat.mul_left_comm k (m*y+dy),
    Nat.mul_comm k (m*y+dy)] at left
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul (m*y+dy) (m*x+dx)]
  omega

theorem base_error (hb : 0 < b) (u v t : Word b) (hi : Bool) :
    Fits hi (rate u v) (((rate u v).1+(rate u v).2)*b^t.length) (fst (u++t)) (snd (u++t)) := by
  let m := b^v.length-1
  have eq : b^v.length = m+1 := (Nat.sub_add_cancel (Nat.pow_pos hb)).symm
  have x : fst (u++v)-fst u = m*fst u+fst v := by
    rw [fst_append,eq,Nat.succ_mul]
    omega
  have y : snd (u++v)-snd u = m*snd u+snd v := by
    rw [snd_append,eq,Nat.succ_mul]
    omega
  have vx : fst v ≤ m := by have := fst_lt hb v; omega
  have vy : snd v ≤ m := by have := snd_lt hb v; omega
  simp only [Fits,rate,x,y,fst_append u t,snd_append u t]
  split
  · exact right_error vx (Nat.le_of_lt (snd_lt hb t))
  · rw [Nat.add_comm (m*snd u+snd v) (m*fst u+fst v)]
    exact right_error vy (Nat.le_of_lt (fst_lt hb t))

variable (A : Reader b Q) [DecidableEq Q]

/-- Every candidate p/q has an explicit infinite family on the graph.
Both coordinates have the same geometric scale. The integer error on
this family is constant, including the first member at k=0. -/
theorem ray (hb : 0 < b) (read : A.Reads (fun a c => F a=c)) (mem : r ∈ rates A) :
    ∃ a c d e, 0 < d ∧ d ≤ A.states.length ∧ e < A.states.length ∧
      a < b^(2*(A.states.length-1)) ∧ c < b^(2*(A.states.length-1)) ∧
      (∀ hi, Fits hi r (budget A r) a c) ∧
      ∀ k, F (a + scale b d e k*r.2) = c + scale b d e k*r.1 := by
  obtain ⟨u,v,h,rfl⟩ := (mem_rates A _).mp mem
  obtain ⟨w,acc⟩ := h.finish
  obtain ⟨t,short,e⟩ := A.shorten (A.run A.initial u) w
  have accepted : A.accept (A.run A.initial (u++t))=true := by
    rwa [A.run_append,e,← A.run_append]
  have pos : 0 < v.length := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bad := h.grows
    rw [List.length_eq_zero_iff.mp zero,List.append_nil] at bad
    exact Nat.lt_irrefl _ bad
  have le := h.short
  rw [List.length_append] at le
  have total : (u++t).length ≤ 2*(A.states.length-1) := by rw [List.length_append]; omega
  have power := Nat.pow_le_pow_right hb total
  refine ⟨fst (u++t),snd (u++t),v.length,t.length,pos,by omega,short,
    Nat.lt_of_lt_of_le (fst_lt hb _) power,Nat.lt_of_lt_of_le (snd_lt hb _) power,?_,?_⟩
  · intro hi
    exact (base_error hb u v t hi).weaken
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega : t.length ≤ A.states.length-1)))
  · intro k
    have same := A.pump A.initial u v t h.loop k
    have correct := (read (u++(copies v k++t))).mp (by rwa [same])
    obtain ⟨x,y⟩ := increments hb u v t k
    rwa [x,y] at correct

/-- Either error inequality holds at arbitrarily large arguments,
with exactly the same budget as the main one-sided bound. -/
theorem frequent (hb : 0 < b) (read : A.Reads (fun a c => F a=c)) (mem : r ∈ rates A)
    (hi : Bool) (N : Nat) : ∃ x, N ≤ x ∧ Fits hi r (budget A r) x (F x) := by
  obtain ⟨a,c,d,e,_,_,_,_,_,fit,eq⟩ := ray A hb read mem
  have le := Nat.le_trans (scale_le hb d e N)
    (Nat.le_mul_of_pos_right _ (rates_pos A _ mem))
  refine ⟨a+scale b d e N*r.2,by omega,?_⟩
  rw [eq]
  exact (fit hi).add (dx := r.2) (dy := r.1) (Beats.refl hi r) _

end IMark.Driven.Joint.Slope
