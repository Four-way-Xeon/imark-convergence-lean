import IMark.Research.RaySlopeRead

/-!
# Ten labels per ternary ray bound the size of a collected sample

A sampled centre is first transported to the eventual regime, then
assigned to one representative. The transport and decoding together
use at most eight powers of two. One further power accounts for the
initial multiplier of the sample. With this label fixed, two samples
assigned to the same representative would violate `Seed.no_ratio`.
-/

namespace IMark.Long.OutcomeLoss.SlopeBudget

open Cascade Rank Density Mantissa
open scoped Classical

variable {u v b n D U k i j r x y z : Nat} {P : Nat → Prop}

private theorem normal_good {s : Seed} (hs : s.Good P n D) :
    s.normal.Good (fun _ => True) n (2*D) := by
  obtain ⟨ha,sd,_,e⟩ := hs
  refine ⟨.inr rfl,by change s.d ≤ 2*D; omega,trivial,?_⟩
  change Near (s.d*(2^s.bit*s.x)) (2*n) (2*D)
  rcases ha with h|h
  · rw [Seed.bit,ite_eq_left h,Nat.pow_one,Nat.mul_left_comm s.d 2]
    rw [h,Nat.one_mul] at e
    exact e.mul 2
  rw [Seed.bit,ite_eq_right (by omega),Nat.pow_zero,Nat.one_mul]
  rw [h] at e
  exact e.widen (by omega)

private theorem normal_apart {s t : Seed} (h : s.Apart t) :
    s.normal.Apart t.normal := by
  rcases h with a|⟨e,f,g⟩
  · exact .inl a
  refine .inr ⟨e,rfl,?_⟩
  change 2^s.bit*s.x+100000000000000 ≤ 2^t.bit*t.x
  have eq : s.bit = t.bit := by simp only [Seed.bit,f]
  rw [eq]
  have m := Nat.mul_le_mul_left (2^t.bit) g
  rw [Nat.mul_add] at m
  have := Nat.le_mul_of_pos_left 100000000000000
    (Nat.pow_pos (n := t.bit) (by decide : 0 < 2))
  omega

private def Linked (x z c : Nat) : Prop :=
  ∃ j k : Nat, Near (3^j*(5*x)) ((2^c*3^k)*z) (3^j*9000000000000)

private theorem link {s : Seed} (h : Direction.Origin (5*s.x) z) :
    ∃ c, c < 10 ∧ Linked s.normal.x z c := by
  obtain ⟨w,j,l,hw,e⟩ := h
  refine ⟨w+s.bit,by unfold Seed.bit; split <;> omega,j,l,?_⟩
  have b := e.mul (2^s.bit)
  change Near (3^j*(5*(2^s.bit*s.x))) ((2^(w+s.bit)*3^l)*z) (3^j*9000000000000)
  rw [Nat.pow_add,
    show 3^j*(5*(2^s.bit*s.x)) = 2^s.bit*(3^j*(5*s.x)) by ac_rfl,
    show 2^w*2^s.bit*3^l*z = 2^s.bit*((2^w*3^l)*z) by ac_rfl]
  apply b.widen
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  unfold Seed.bit Direction.margin
  split <;> decide

private theorem compare_heights (order : j ≤ i)
    (e : Near (3^i*(5*x)) (3^j*(5*y)) (3^i*9000000000000+3^j*9000000000000)) :
    Near (3^(i-j)*x) y (3^(i-j)*40000000000000) := by
  have eq : 3^i = 3^j*3^(i-j) := by rw [← Nat.pow_add,Nat.add_sub_of_le order]
  rw [eq,Nat.mul_assoc (3^j),Nat.mul_assoc (3^j),← Nat.mul_add] at e
  have small := e.cancel (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm _ 5] at small
  have := Nat.pow_pos (n := i-j) (by decide : 0 < 3)
  unfold Near at *
  omega

private theorem no_collision {s t : Seed} {c : Nat}
    (hs : s.Good P n D) (ht : t.Good P n D)
    (far : s.Apart t) (big : source D ≤ n)
    (a : Linked s.normal.x z c) (b : Linked t.normal.x z c) : False := by
  obtain ⟨i,k,h⟩ := a
  obtain ⟨j,l,g⟩ := b
  have left := h.mul (3^l)
  have right := g.mul (3^k)
  rw [show 3^l*(2^c*3^k*z) = 3^k*(2^c*3^l*z) by ac_rfl] at left
  have e := left.trans right.symm
  simp only [← Nat.mul_assoc (3^l) (3^i), ← Nat.mul_assoc (3^k) (3^j), ← Nat.pow_add] at e
  rcases Nat.le_total (k+j) (l+i) with sense|sense
  · exact Seed.no_ratio (normal_good hs) (normal_good ht) rfl
      (.inl (normal_apart far)) big _ (compare_heights sense e)
  rw [Nat.add_comm (3^(l+i)*9000000000000)] at e
  exact Seed.no_ratio (normal_good ht) (normal_good hs) rfl
    (.inr (normal_apart far)) big _ (compare_heights sense e.symm)

/-- Reserve ten disjoint labels for each marked index. -/
private def slots (f : Nat → Nat) (a : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => (List.range (10*f a)).map (10*a+·) ++ slots f (a+1) t

private theorem length_slots (f : Nat → Nat) (a t : Nat) :
    (slots f a t).length = 10*total f a t := by
  induction t generalizing a with
  | zero => simp [slots,total]
  | succ t ih => simp [slots,total,ih,Nat.mul_add]

private theorem mem_slots {f : Nat → Nat} {a t q c : Nat} (lo : a ≤ q)
    (hi : q < a+t) (on : f q = 1) (col : c < 10) : 10*q+c ∈ slots f a t := by
  induction t generalizing a with
  | zero => omega
  | succ t ih =>
    rw [slots,List.mem_append]
    by_cases h : q = a
    · subst q
      exact .inl (List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩)
    exact .inr (ih (by omega) (by omega))

private theorem serve (g : Star u v) {f : Nat → Nat}
    (read : ∀ {y}, 100*b+100 ≤ y → extra u v y → Direction.Source P U b y)
    (mark : ∀ q, P q → f q = 1) (big : source D ≤ n)
    (samples : Collected (center u v) n D k) :
    k ≤ 10*total f b (2*b) := by
  obtain ⟨s,good,apart⟩ := samples
  have choose (i : Nat) : ∃ q c, i < k →
      b ≤ q ∧ q < 3*b ∧ f q = 1 ∧ c < 10 ∧ Linked (s i).normal.x (U*q) c := by
    by_cases hi : i < k
    · have hit := good i hi
      obtain ⟨q,⟨lo,up,ev⟩,h⟩ := Direction.detect g read (Seed.range hit big).1
        (of_center g _ hit.2.2.1)
      obtain ⟨c,hc,e⟩ := link h
      exact ⟨q,c,fun _ => ⟨lo,up,mark q ev,hc,e⟩⟩
    exact ⟨0,0,fun bad => (hi bad).elim⟩
  obtain ⟨q,hq⟩ := Classical.skolem.mp choose
  obtain ⟨c,hc⟩ := Classical.skolem.mp hq
  let words := (List.range k).map (fun i => 10*q i+c i)
  have sub : words ⊆ slots f b (2*b) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨lo,up,ev,col,_⟩ := hc i (List.mem_range.mp hi)
    exact mem_slots lo (by omega) ev col
  have disjoint : words.Nodup := by
    unfold words List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    intro eq
    obtain ⟨_,_,_,ci,li⟩ := hc i hi
    obtain ⟨_,_,_,cj,lj⟩ := hc j hj
    rw [show q j = q i by omega,show c j = c i by omega] at lj
    exact no_collision (good i hi) (good j hj) (apart i j lt hj) big li lj
  have h := disjoint.length_le_of_subset sub
  simpa only [words,List.length_map,List.length_range,length_slots] using h

/-- A finite slope bounds every sufficiently well-separated collected family. -/
theorem size_le_slope {p : Nat} (g : Star u v) (lin : Linear u v p)
    (big : source D ≤ n) (samples : Collected (center u v) n D k) : k ≤ p := by
  have fail : ¬ Pointwise u v := fun pt => lin.excludes (superlog g pt)
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨b,h⟩ := Phase14.Tail.failure_iff.mp fail
    rw [unique lin (Direction.rate14 h)]
    exact serve (.inl ⟨rfl,rfl⟩) (Direction.source14 h)
      (fun _ hr => mark_iff.mpr hr) big samples
  obtain ⟨b,h⟩ := Phase23.failure_iff_rays.mp fail
  rw [unique lin (Direction.rate23 h)]
  have le : k ≤ 10*RayCounts.triples Rays.event b := by
    apply serve (.inr ⟨rfl,rfl⟩) (Direction.source23 h) _ big samples
    intro q hq
    change (if Rays.event q then 1 else 0) = 1
    exact ite_eq_left hq
  unfold RayCounts.loss
  omega

end IMark.Long.OutcomeLoss.SlopeBudget
