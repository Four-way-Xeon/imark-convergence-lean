import IMark.Research.GrowthStars
import IMark.Research.ScaleTransfer

/-!
# Recovering two pointwise tests from a common winning bit

At a given heap retain just the bit saying that *both* games are
winning. For the first game inspect residues 1 and 4 modulo five,
for the second inspect residues 2 and 3. In each pair of columns
take the disjunction. These two traces recover the separate
pointwise questions and the separate lower-density questions.

The argument also applies to any rule intermediate between AND
and OR of the two ordinary winning bits of one game. The choice
may depend on the entire outcome sequence and on the block.
-/

namespace IMark.Long.Cross

open Rank Tracks IMark.GrowthScale
open IMark.Ternary (tally LowerDensity)

variable {u v b n m N : Nat} {P : Nat → Prop}

/-- The single bit retained for both games together. -/
def Win (x : Nat) := value 1 4 x ≠ 0 ∧ value 2 3 x ≠ 0

def Signal (u v x : Nat) := Win (x+u) ∨ Win (x+v)

def Joint (u v n : Nat) := Signal u v (5*n)

def Both (u v n : Nat) := value u v (5*n+u) ≠ 0 ∧ value u v (5*n+v) ≠ 0
def Either (u v n : Nat) := value u v (5*n+u) ≠ 0 ∨ value u v (5*n+v) ≠ 0

def Pick (u v : Nat) (s : Nat → Bool) (n : Nat) :=
  value u v (5*n+(if s n then u else v)) ≠ 0

instance (u v : Nat) : DecidablePred (Signal u v) := fun _ => by unfold Signal Win; infer_instance
instance (u v : Nat) : DecidablePred (Joint u v) := fun _ => by unfold Joint; infer_instance
instance (u v : Nat) : DecidablePred (Both u v) := fun _ => by unfold Both; infer_instance
instance (u v : Nat) : DecidablePred (Either u v) := fun _ => by unfold Either; infer_instance

structure Sample (u v : Nat) (P : Nat → Prop) : Prop where
  contains : ∀ n, Both u v n → P n
  inside : ∀ n, P n → Either u v n

theorem pick_sample (u v : Nat) (s : Nat → Bool) : Sample u v (Pick u v s) := by
  constructor <;> intro n <;> unfold Pick
  · split <;> exact fun h => by first | exact h.1 | exact h.2
  split
  · exact Or.inl
  exact Or.inr

theorem both_sample (u v : Nat) : Sample u v (Both u v) :=
  ⟨fun _ h => h,fun _ h => .inl h.1⟩

theorem either_sample (u v : Nat) : Sample u v (Either u v) :=
  ⟨fun _ h => .inl h.1,fun _ h => h⟩

/-- The other game's subtraction edges prohibit simultaneous masking
of both observed winning heaps. -/
theorem signal_on (g : Star u v) {x : Nat} (h : value u v (x+u) ≠ 0)
    (k : value u v (x+v) ≠ 0) : Signal u v x := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases z : value 2 3 (x+1) = 0
    · exact .inr ⟨k,add_v_ne (by decide) z⟩
    exact .inl ⟨h,z⟩
  by_cases z : value 1 4 (x+2) = 0
  · exact .inr ⟨add_u_ne (by decide) z,k⟩
  exact .inl ⟨z,h⟩

theorem signal_off (g : Star u v) {x : Nat} (h : value u v (x+u) = 0)
    (k : value u v (x+v) = 0) : ¬ Signal u v x := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun z => z.elim (fun e => e.1 h) (fun e => e.1 k)
  exact fun z => z.elim (fun e => e.2 h) (fun e => e.2 k)

theorem joint_sample (g : Star u v) : Sample u v (Joint u v) := by
  constructor
  · exact fun _ e => signal_on g e.1 e.2
  intro n p
  by_cases e : value u v (5*n+u) = 0
  · exact .inr (fun f => signal_off g e f p)
  exact .inl e

theorem Sample.center (h : Sample u v P) (g : Star u v) (z : value u v (5*n) = 0) :
    P n :=
  h.contains n ⟨add_u_ne g.pos.1 z,add_v_ne (Nat.lt_trans g.pos.1 g.pos.2) z⟩

private def positions (x : Nat) := [x/5,(x+4)/5,2*x/5,3*x/5]

/-- Every marked block is accounted for by an extra zero. An extra
zero can pay for at most four different block indices. -/
private theorem pay (g : Star u v) (hn : 0 < n)
    (atHeap : m = 5*n+u ∨ m = 5*n+v) (win : value u v m ≠ 0) :
    ∃ d x, 0 < d ∧ d ≤ 3 ∧ OutcomeLoss.extra u v x ∧
      5*n ≤ d*x+4 ∧ d*x ≤ 5*n+4 ∧ x ≤ 5*n+4 ∧ n ∈ positions x := by
  obtain ⟨hu,hv⟩ := g.pos
  unfold Star at g
  unfold OutcomeLoss.extra Matching.Ideal positions
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  by_cases z : value u v (m-v) = 0
  · exact ⟨1,m-v,by omega,by omega,⟨by omega,z⟩,by omega⟩
  by_cases w : value u v (m-u) = 0
  · exact ⟨1,m-u,by omega,by omega,⟨by omega,w⟩,by omega⟩
  rcases gate_cases (gate_of_ne hu hv (by omega) win z w) with ⟨hd,e⟩|⟨hd,e⟩
  · exact ⟨2,m/2,by omega,by omega,⟨by omega,e⟩,by omega⟩
  exact ⟨3,m/3,by omega,by omega,⟨by omega,e⟩,by omega⟩

private theorem Sample.source (h : Sample u v P) (g : Star u v) (p : P n) :
    ∃ d x, 0 < d ∧ d ≤ 3 ∧ OutcomeLoss.extra u v x ∧
      5*n ≤ d*x+4 ∧ d*x ≤ 5*n+4 ∧ x ≤ 5*n+4 ∧ n ∈ positions x := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have z : value u v (5*0) = 0 := by
      rw [value_eq]
      have hn (a : Nat) : ¬(0 < a ∧ a = 0) := by omega
      simp [moves,IMark.moves,divisions,mex_eq_zero_iff,hn]
    exact ⟨1,0,by decide,by decide,OutcomeLoss.of_center g 0 z,by decide⟩
  rcases h.inside n p with hu|hv
  · exact pay g hn (.inl rfl) hu
  exact pay g hn (.inr rfl) hv

theorem Sample.extra_interior (h : Sample u v P) (g : Star u v) (hb : 1 < b)
    (full : Interior b P) : Interior b (OutcomeLoss.extra u v) := by
  apply full.rational (N := 0) (D := 5) (E := 4) hb
  intro n _ p
  obtain ⟨d,x,hd,hi,e,lo,up,_⟩ := h.source g p
  exact ⟨5,d,x,by omega,by omega,hd,by omega,e,lo,up⟩

/-- One may use any positive power of three as the observation base. -/
theorem Sample.pointwise (h : Sample u v P) (g : Star u v) (hb : 0 < b) :
    Pointwise u v ↔ Interior (3^b) P := by
  constructor
  · intro pw
    have full : Interior 3 (fun n => value u v (5*n) = 0) :=
      (Stars.pointwise_iff_interior g).mp pw
    have here : Interior 3 P :=
      full.dilate (by decide) (by decide : 0 < 1) (fun _ z => by rw [Nat.one_mul]; exact h.center g z)
    exact here.power (by decide) hb
  intro full
  have large : 1 < 3^b := Nat.one_lt_pow (by omega) (by decide)
  exact ((Stars.extra_interior_iff g large).mp (h.extra_interior g large full)).resolve_left
    (fun never => never ⟨b,rfl⟩)

theorem joint_pointwise (g : Star u v) :
    Pointwise u v ↔ IMark.Ternary.Interior (Joint u v) :=
  (joint_sample g).pointwise g (by decide : 0 < 1)

variable [DecidablePred P]

theorem Sample.lower (h : Sample u v P) (g : Star u v) (N : Nat) :
    tally (fun m => value u v (5*m) = 0) N ≤ tally P N := by
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro i hi
  obtain ⟨mem,z⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨mem,decide_eq_true (h.center g (of_decide_eq_true z))⟩

theorem Sample.upper (h : Sample u v P) (g : Star u v) (N : Nat) :
    tally P N ≤ 4*tally (IMark.Dyadic.Extra u) (5*N) := by
  let L := (List.range (5*N)).filter (fun m => decide (IMark.Dyadic.Extra u m))
  have sub : ((List.range N).filter fun n => decide (P n)) ⊆ L.flatMap positions := by
    intro n hn
    obtain ⟨mem,p⟩ := List.mem_filter.mp hn
    have := List.mem_range.mp mem
    obtain ⟨_,x,_,_,⟨off,z⟩,_,_,bound,ok⟩ := h.source g (of_decide_eq_true p)
    have eq : v = 5-u := by unfold Star at g; omega
    unfold Matching.Ideal at off
    subst v
    exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨z,by omega,by omega⟩⟩,ok⟩
  have le := List.Nodup.length_le_of_subset (List.nodup_range.filter _) sub
  have eq : (L.flatMap positions).length = 4*L.length := by
    simp [List.length_flatMap,positions,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [eq] at le
  exact le

theorem Sample.density (h : Sample u v P) (g : Star u v) :
    LowerDensity P ↔ LowerDensity (fun n => value u v (5*n) = 0) := by
  constructor
  · rintro ⟨C,S,hc,bound⟩
    have dense : LowerDensity (IMark.Dyadic.Extra u) := by
      refine ⟨8*(4*C),5*(S+1),by omega,?_⟩
      intro M large
      have mono : tally (IMark.Dyadic.Extra u) (5*(M/5)) ≤ tally (IMark.Dyadic.Extra u) M := by
        apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
        intro i hi
        obtain ⟨mem,p⟩ := List.mem_filter.mp hi
        have := List.mem_range.mp mem
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),p⟩
      have step := Nat.le_trans (bound (M/5) (by omega)) (Nat.mul_le_mul_left C
        (Nat.le_trans (h.upper g (M/5)) (Nat.mul_le_mul_left 4 mono)))
      rw [Nat.mul_left_comm C 4] at step
      rw [Nat.mul_assoc, Nat.mul_assoc]
      omega
    have eq : v = 5-u := by unfold Star at g; omega
    subst v
    exact IMark.GrowthMass.centers_density (by unfold Star at g; omega) dense
  rintro ⟨C,S,hc,bound⟩
  exact ⟨C,S,hc,fun M big =>
    Nat.le_trans (bound M big) (Nat.mul_le_mul_left C (h.lower g M))⟩

theorem joint_density (g : Star u v) :
    LowerDensity (Joint u v) ↔ LowerDensity (fun n => value u v (5*n) = 0) :=
  (joint_sample g).density g

end IMark.Long.Cross
