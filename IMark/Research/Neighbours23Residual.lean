import IMark.Research.Neighbours23Finite
import IMark.Research.Neighbours23Spacing

/-!
# Uniform restrictions on the remaining bounded-weight case

Suppose the weights stay below R but the full game does not admit a
common settling time. Then one fixed list of smooth multipliers works
for every step D, including multiples of five. Each progression Dn-1
must have arbitrarily long stretches on which every index can reach
a losing term by that list. No translation is needed.
-/

namespace IMark.Long.Neighbours23.Residual

open GrowthSquare (place)
open OffsetGrid (weight Unbounded)
open Pressure (Reach)
open Reverse (Avoid)

variable {x y n D R i j A L : Nat}

def Below (R : Nat) := ∀ x, weight 2 3 x < R

def cap (R : Nat) := 6*(2*(R*R)*144)

theorem cap_eq (R : Nat) : cap R = 1728*R^2 := by
  unfold cap
  rw [Nat.pow_two,show 1728 = 6*2*144 by decide]
  ac_rfl

theorem Below.pos (h : Below R) : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0)

private theorem Below.right (h : Below R) (hx : 0 < x)
    (blank : Avoid x (2*(R*R)*144)) : Z (144*x+1) := by
  obtain ⟨a,b,ha,hb,_,cap⟩ := Aligned.balanced h.pos
  have pos := h.pos
  obtain ⟨i,j,hi,hj,z⟩ := Aligned.box_multiple (u := 2) (v := 3)
    (x := 144*x) (r := R-1) (a := a) (b := b) (by omega) (by omega)
    (Nat.le_sub_one_of_lt (h _))
  rw [show 144*x*(2^i*3^j) = 144*place x i j by unfold place; ac_rfl] at z
  have room : 2^i*3^j ≤ 2*(R*R) := Nat.le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
      (Nat.pow_le_pow_right (by decide) hj)) cap
  have reach : Reach x (place x i j) (2*(R*R)) := ⟨i,j,rfl,room⟩
  have left := blank _ (reach.trans (show Reach (place x i j) (144*place x i j) 144 from
      ⟨4,2,rfl,by decide⟩))
  apply blank.down hx room
  apply Classical.byContradiction
  intro no
  have large := GrowthSquare.pos hx i j
  have q := GrowthLadder23.Quiet.left (by omega) (by omega) ⟨left,no⟩
  exact Tracks.sub_u_ne (by decide) (by omega) z q.2

/-- A missing reset is witnessed by an unshifted left hit. -/
theorem Below.alternative (h : Below R) (hx : 2 ≤ x) :
    gateBit (12*x-10) = true ∨ ∃ i j, 2^i*3^j ≤ cap R ∧ Z (place x i j-1) := by
  by_cases found : ∃ i j, 2^i*3^j ≤ cap R ∧ Z (place x i j-1)
  · exact .inr found
  have blank : Avoid x (cap R) := by
    rintro _ ⟨i,j,rfl,le⟩ z
    exact found ⟨i,j,le,z⟩
  have large := Nat.mul_pos h.pos h.pos
  have left : ¬ Z (2*x-1) := blank _ ⟨1,0,rfl,by unfold cap; omega⟩
  have four (m : Nat) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) :
      Z (6*m*x-4) := by
    have step : Reach x (m*x) 6 := by
      rcases hm with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,0,rfl,by decide⟩
      · exact ⟨1,0,rfl,by decide⟩
      · exact ⟨0,1,rfl,by decide⟩
      · exact ⟨2,0,rfl,by decide⟩
      · exact ⟨1,1,rfl,by decide⟩
    have more : Avoid (m*x) (2*(R*R)*144) := fun _ r => blank _ (step.trans r)
    have small : Avoid (m*x) 144 := fun _ r => more _ (r.weaken (by omega))
    have le := Nat.le_mul_of_pos_left x (by omega : 0 < m)
    rw [Nat.mul_assoc]
    exact small.four (by omega) (h.right (by omega) more)
  rw [gateBit_iff,show 3*(12*x-10)+16 = 36*x-14 by omega,
    show 2*(12*x-10)+11 = 24*x-9 by omega,
    show 3*(12*x-10)+17 = 36*x-13 by omega]
  exact .inl (Reverse.sparks hx left four)

def Hit (R D n : Nat) := ∃ i j, 2^i*3^j ≤ cap R ∧ Z (D*(2^i*3^j*n)-1)

theorem Below.uniform (h : Below R) (hd : 0 < D)
    (miss : ∀ a, A ≤ a → ∃ j, j ≤ L ∧ ¬ Hit R D (a+j)) :
    PaperBound 2 3 (12*(12*D*(A+L+2))+749) := by
  apply bound_of_gates
  intro b
  have quotient : 0 ≤ b/(12*D) := Nat.zero_le _
  let a := b/(12*D)+A+2
  obtain ⟨j,le,no⟩ := miss a (by unfold a; omega)
  have lo : 2 ≤ D*(a+j) := Nat.le_trans (by unfold a; omega : 2 ≤ a+j)
    (Nat.le_mul_of_pos_left _ hd)
  have rem := Nat.mod_lt b (by omega : 0 < 12*D)
  have div := Nat.div_add_mod b (12*D)
  have eq : 12*(D*(a+j)) = (12*D)*(b/(12*D))+(12*D)*(A+j+2) := by
    unfold a
    rw [← Nat.mul_assoc 12,← Nat.mul_add]
    congr 1
    omega
  have min := Nat.mul_le_mul_left (12*D) (by omega : 2 ≤ A+j+2)
  have max := Nat.mul_le_mul_left (12*D) (by omega : A+j+2 ≤ A+L+2)
  refine ⟨12*(D*(a+j))-10,by omega,by omega,(h.alternative lo).resolve_right ?_⟩
  rintro ⟨i,k,room,z⟩
  exact no ⟨i,k,room,by rw [Nat.mul_left_comm D]; exact z⟩

theorem Below.runs (h : Below R) (fail : ¬ ∃ c, PaperBound 2 3 c)
    (hd : 0 < D) (A L : Nat) :
    ∃ a, A ≤ a ∧ ∀ j, j ≤ L → Hit R D (a+j) := by
  apply Classical.byContradiction
  intro no
  apply fail
  refine ⟨_,h.uniform (A := A) (L := L) hd ?_⟩
  intro a ha
  apply Classical.byContradiction
  intro none
  exact no ⟨a,ha,fun j hj => Classical.byContradiction fun miss => none ⟨j,hj,miss⟩⟩

namespace Count

variable {B d H : Nat}

def row (B i n : Nat) : List Nat :=
  ((List.range n).map fun j => 2^i*3^j).filter (fun d => decide (d ≤ B))

def table (B : Nat) : List Nat :=
  (List.range (B.log2+1)).flatMap fun i => row B i (B.log2+1)

/-- Sum a truncated geometric row using its largest surviving term. -/
private theorem row_sum (B i n : Nat) :
    2*(row B i n).sum ≤ 2^i*3^n ∧ 2*(row B i n).sum ≤ 3*B := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,List.range_succ,List.map_append,List.filter_append,List.sum_append,
      Nat.pow_succ 3,← Nat.mul_assoc]
    unfold row at ih
    by_cases le : 2^i*3^n ≤ B
    · simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,
        decide_eq_true le,ite_true,List.sum_cons,List.sum_nil]
      omega
    simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,
      decide_eq_false le,Bool.false_eq_true,ite_false,List.sum_nil]
    omega

theorem table_sum (B : Nat) : 2*(table B).sum ≤ 3*B*(B.log2+1) := by
  have size (s : List Nat) : 2*(s.flatMap fun i => row B i (B.log2+1)).sum ≤ 3*B*s.length := by
    induction s with
    | nil => simp
    | cons i l ih =>
      have lim := (row_sum B i (B.log2+1)).2
      rw [List.flatMap_cons,List.sum_append,List.length_cons,Nat.mul_succ]
      omega
  simpa [table] using size (List.range (B.log2+1))

theorem table_in (bound : 2^i*3^j ≤ B) : 2^i*3^j ∈ table B := by
  have hi := Nat.le_trans (Nat.le_mul_of_pos_right (2^i)
      (Nat.pow_pos (n := j) (by decide : 0 < 3))) bound
  have hj := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)
    (Nat.le_trans (Nat.le_mul_of_pos_left (3^j)
      (Nat.pow_pos (n := i) (by decide : 0 < 2))) bound)
  have pos : B ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hi)
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_log2 pos).mpr hi)),List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log2 pos).mpr hj)),rfl⟩,
      decide_eq_true bound⟩⟩

theorem table_pos (hd : d ∈ table B) : 0 < d := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

/-- Weight a colour by the length of the interval to which it maps. -/
theorem select (s : List Nat) (f : Nat → List Nat)
    (pos : 0 < H) (cover : H ≤ (s.flatMap f).length) :
    ∃ d ∈ s, d*H ≤ s.sum*(f d).length := by
  apply Classical.byContradiction
  intro no
  have bound (l : List Nat) (sub : l ⊆ s) :
      s.sum*(l.flatMap f).length+l.length ≤ l.sum*H := by
    induction l with
    | nil => simp
    | cons d l ih =>
      have strict : s.sum*(f d).length < d*H :=
        Nat.lt_of_not_ge fun le => no ⟨d,sub (by simp),le⟩
      have old := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,List.length_append,List.length_cons,List.sum_cons,Nat.mul_add,
        Nat.add_mul]
      omega
  have e := bound s (fun _ h => h)
  have u := Nat.mul_le_mul_left s.sum cover
  have zero : s.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp zero,List.flatMap_nil,List.length_nil] at cover
  omega

def total (D a L : Nat) :=
  ((List.range L).filter fun j => decide (Z (D*(a+j)-1))).length

private def hits (D a L d : Nat) :=
  (List.range L).filter fun j => decide (Z (D*(d*(a+j))-1))

private theorem dilation (hd : 0 < d) (D a H : Nat) :
    (hits D a H d).length ≤ total D (d*a) (d*H) := by
  have nd : (hits D a H d).Nodup := List.filter_sublist.nodup List.nodup_range
  have unique : ((hits D a H d).map (d*·)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne] at nd
    exact nd.imp fun neq eq => neq (Nat.eq_of_mul_eq_mul_left hd eq)
  have sub : (hits D a H d).map (d*·) ⊆
      (List.range (d*H)).filter fun j => decide (Z (D*(d*a+j)-1)) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,t⟩ := List.mem_filter.mp hj
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mul_lt_mul_of_pos_left
      (List.mem_range.mp b) hd),by rwa [← Nat.mul_add]⟩
  simpa only [total,List.length_map] using unique.length_le_of_subset sub

/-- From H marked indices recover one whole interval of length at
least H in the original progression. -/
theorem recover {a : Nat} (pos : 0 < H)
    (seen : ∀ j, j < H → Hit R D (a+j)) :
    ∃ d, 0 < d ∧ 2*(d*H) ≤ 3*cap R*((cap R).log2+1)*total D (d*a) (d*H) := by
  let s := table (cap R)
  let f := hits D a H
  have sub : List.range H ⊆ s.flatMap f := by
    intro j hj
    obtain ⟨p,q,le,z⟩ := seen j (List.mem_range.mp hj)
    exact List.mem_flatMap.mpr ⟨_,table_in le,List.mem_filter.mpr ⟨hj,decide_eq_true z⟩⟩
  have bound : H ≤ (s.flatMap f).length := by
    simpa only [List.length_range] using List.nodup_range.length_le_of_subset sub
  obtain ⟨d,md,amount⟩ := select s f pos bound
  have hd := table_pos md
  refine ⟨d,hd,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left 2 amount)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (table_sum _) (dilation hd D a H)

end Count

/-- A single estimate works simultaneously for every positive step.
The starting point and length of the dense interval remain free. -/
theorem Below.dense (h : Below R) (fail : ¬ ∃ c, PaperBound 2 3 c)
    (hd : 0 < D) (A H : Nat) :
    ∃ a L, A ≤ a ∧ H < L ∧
      2*L ≤ 3*cap R*((cap R).log2+1)*Count.total D a L := by
  obtain ⟨s,lo,g⟩ := h.runs fail hd A H
  obtain ⟨d,pos,le⟩ := Count.recover (Nat.succ_pos H) (fun _ hj => g _ (by omega))
  exact ⟨d*s,d*(H+1),Nat.le_trans lo (Nat.le_mul_of_pos_left _ pos),
    Nat.le_mul_of_pos_left _ pos,le⟩

/-- An explicit positive resolution under one upper density estimate.
The assumed estimate concerns all sufficiently long, sufficiently late
intervals on a single progression. -/
theorem Below.uniform_of_sparse (h : Below R) (hd : 0 < D) {A H : Nat}
    (sparse : ∀ a L, A ≤ a → H < L →
      3*cap R*((cap R).log2+1)*Count.total D a L < 2*L) :
    PaperBound 2 3 (12*(12*D*(A+H+2))+749) := by
  apply h.uniform (A := A) (L := H) hd
  intro a ha
  apply Classical.byContradiction
  intro none
  have all (j : Nat) (hj : j < H+1) : Hit R D (a+j) :=
    Classical.byContradiction fun no => none ⟨j,by omega,no⟩
  obtain ⟨d,pos,le⟩ := Count.recover (Nat.succ_pos H) all
  exact Nat.not_le_of_lt (sparse (d*a) (d*(H+1))
    (Nat.le_trans ha (Nat.le_mul_of_pos_left _ pos)) (Nat.le_mul_of_pos_left _ pos)) le

/-- The density constant is independent of the step. -/
theorem simultaneous (limited : ¬ Unbounded 2 3) (fail : ¬ ∃ c, PaperBound 2 3 c) :
    ∃ C, 0 < C ∧ ∀ D, 0 < D → ∀ A H, ∃ a L, A ≤ a ∧ H < L ∧
      2*L ≤ C * Count.total D a L := by
  unfold Unbounded at limited
  obtain ⟨b,small⟩ := Classical.not_forall.mp limited
  have h : Below (b+1) := fun x => Nat.lt_succ_of_le
    (Nat.le_of_not_gt (fun le => small ⟨x,le⟩))
  refine ⟨3*cap (b+1)*((cap (b+1)).log2+1),?_,fun _ hd => h.dense fail hd⟩
  have pos : 0 < cap (b+1) := by
    rw [cap_eq]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  exact Nat.mul_pos (Nat.mul_pos (by decide) pos) (Nat.succ_pos _)

private theorem late_choice (P : Nat → Nat → Prop) {B : Nat}
    (late : ∀ A, ∃ n d, A ≤ n ∧ 0 < d ∧ d ≤ B ∧ P n d) :
    ∃ d, 0 < d ∧ d ≤ B ∧ ∀ A, ∃ n, A ≤ n ∧ P n d := by
  induction B with
  | zero =>
    obtain ⟨_,_,_,p,b,_⟩ := late 0
    omega
  | succ B ih =>
    by_cases last : ∀ A, ∃ n, A ≤ n ∧ P n (B+1)
    · exact ⟨B+1,by omega,Nat.le_refl _,last⟩
    obtain ⟨cut,no⟩ := Classical.not_forall.mp last
    have fewer (A : Nat) : ∃ n d, A ≤ n ∧ 0 < d ∧ d ≤ B ∧ P n d := by
      obtain ⟨n,d,lo,p,hi,w⟩ := late (A+cut)
      have neq : d ≠ B+1 := fun e => no ⟨n,by omega,e ▸ w⟩
      exact ⟨n,d,by omega,p,by omega,w⟩
    obtain ⟨d,p,le,w⟩ := ih fewer
    exact ⟨d,p,by omega,w⟩

/-- For each requested length, even the bound on the difference is
independent of D. The difference is measured in progression indices. -/
theorem Below.progressions (h : Below R) (fail : ¬ ∃ c, PaperBound 2 3 c)
    (hl : 0 < L) :
    ∃ B, ∀ D, 0 < D → ∃ d, 0 < d ∧ d ≤ B ∧ ∀ A, ∃ n, A ≤ n ∧
      ∀ i, i < L → Z (D*(n+i*d)-1) := by
  obtain ⟨b,find⟩ := Spacing.progression hl (Nat.succ_pos (cap R))
  refine ⟨cap R*b,?_⟩
  intro D hd
  apply late_choice (fun n d => ∀ i, i < L → Z (D*(n+i*d)-1))
  intro A
  obtain ⟨s,lo,all⟩ := h.runs fail hd A b
  have colour (j : Nat) : ∃ q, q ≤ cap R ∧ (j ≤ b →
      0 < q ∧ Z (D*(q*(s+j))-1)) := by
    by_cases sm : j ≤ b
    · obtain ⟨u,v,up,z⟩ := all j sm
      exact ⟨_,up,fun _ => ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),z⟩⟩
    exact ⟨0,Nat.zero_le _,fun e => (sm e).elim⟩
  obtain ⟨f,c⟩ := Classical.skolem.mp colour
  obtain ⟨a,d,q,pos,room,same⟩ := find f (fun j => Nat.lt_succ_of_le (c j).1)
  have de := Nat.le_mul_of_pos_left d hl
  have first : f a = q := by simpa using same 0 hl
  have qpos : 0 < q := first ▸ ((c a).2 (by omega)).1
  have qle : q ≤ cap R := first ▸ (c a).1
  refine ⟨q*(s+a),q*d,Nat.le_trans (by omega : A ≤ s+a)
    (Nat.le_mul_of_pos_left _ qpos),Nat.mul_pos qpos pos,
    Nat.mul_le_mul qle (by omega),?_⟩
  intro i hi
  have room' := Nat.mul_le_mul_right d (Nat.le_of_lt hi)
  have hit := ((c (a+i*d)).2 (by omega)).2
  rw [same _ hi] at hit
  rw [show q*(s+a)+i*(q*d) = q*(s+(a+i*d)) by
    rw [Nat.mul_left_comm i q,← Nat.mul_add,Nat.add_assoc]]
  exact hit

end IMark.Long.Neighbours23.Residual
